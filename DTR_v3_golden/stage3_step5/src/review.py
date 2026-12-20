"""Independent, strictly offline audit. Synthetic receipts never grant live acceptance."""
from common import *
from collections import Counter,defaultdict
import audit_money,policy,paired_stats,sqlite3,contextlib,csv
from replay import Replay
from ledger import recorded,sqlitefile,exclusive
from verifier import Pool,version
def table(file,items):
    with file.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(items[0]));w.writeheader();w.writerows(items)
def check_schedule(base,qs,replay,attempts):
    states={};inputs={};summary=[];pairs=[]
    prior=read(DATA/'prior.json')
    for p,q in qs.items():
        st,doc=replay.play(q,'prefix',[],None)
        states[p]=st;inputs[p]=doc['events'];summary.append(dict(p=p,arm='prefix',solved=int(st['solved']),reset=[],first=next((e['round']for e in doc['events']if e['verified']),0)))
    cohort=[p for p in qs if not states[p]['solved']]
    selection=read(base/'data/selection.json')
    require(selection['eligible']==cohort and set(selection['assigned'])==set(cohort),'postselection')
    order={p:[]for p in qs}
    times=defaultdict(list)
    for row in attempts:
        p,a,r=row['p'],row['arm'],row['r']
        if a not in order[p]:order[p].append(a)
        times[p,a,r].append(row['batch'])
    prefix_end=max(z['batch']for z in attempts if z['arm']=='prefix')
    require(all(z['batch']>prefix_end for z in attempts if z['arm']!='prefix'),'non-global prefix freeze')
    for p in qs:
        require(max(times[p,'prefix',1])<min(times[p,'prefix',2]),'prefix barrier')
        if p not in cohort:require(order[p]==['prefix'],'unauthorized suffix')
    for j,p in enumerate(cohort):
        pos=prior['positions'][j]
        masks=policy.audit_decide(inputs[p],pos['draw'])
        require(selection['assigned'][p]==dict(origin=sha(states[p]),position=j+1,draw=pos['draw'],order=pos['order'],actions=masks),'allocation mismatch')
        require(order[p]==['prefix',*pos['order']],'arm ordering')
        line={'p':p};last=prefix_end
        for a in pos['order']:
            for r in range(3,6):
                require(min(times[p,a,r])>last,'round barrier');last=max(times[p,a,r])
            _,doc=replay.play(qs[p],a,masks[a],states[p])
            line[a]=int(doc['solved'])
            summary.append(dict(p=p,arm=a,solved=line[a],reset=masks[a],first=next((e['round']for e in doc['events'] if e['verified']),0)))
        pairs.append({k:line[k]for k in ('p',*ARMS)})
    require(len(replay.rec)==8*len(qs)+72*len(cohort),'seat cardinality')
    return summary,pairs,replay.finish()
def lean_review(jobs,out,n_workers=3):
    good=[j for j in jobs if j['expected']['ok']]
    strata=defaultdict(list);results=[];samples=[]
    for job in jobs:
        if job['expected']['ok']:continue
        error=job['expected']['error']
        kind='format' if job['skip'] else 'safety' if error.startswith('safety:') else 'lean'
        level=tuple([job['arm'],job['r'],job['kind'],kind])
        strata[level].append(job)
    check=[]
    for level,v in sorted(strata.items()):
        check.extend(sorted(v,key=lambda u:sha(['s3-failure-v1',u['tag']]))[:max(1,(len(v)+19)//20)])
    def failure(w,j):
        if j['skip']:return dict(tag=j['tag'],result='rejected by protocol',reason=j['skip'])
        test=w.verify(j['q'],j['body'],j['visible'],side=j['side'])
        require(not test['ok'],'failure became valid')
        return dict(tag=j['tag'],result='rejected',same_feedback=test['error']==j['expected']['error'])
    if check:
        with Pool(n_workers) as pool:
            samples=[f.result() for f in [pool.call(failure,j)for j in check]]
    def certify(w,j):
        t=j['expected'];res=w.certify(j['q'],t)
        return dict(tag=j['tag'],kind=j['kind'],type=res['reports'][-1]['type_hash'],declaration=t['exact_decl'],source=t['source_sha'],
           axioms=res['reports'][-1]['axioms'],literal=res['literalHeader'],kernel=res['forallKernel'])
    if good:
        with Pool(n_workers,audit=True) as clean:
            results=[f.result() for f in [clean.call(certify,j)for j in good]]
    require(len(results)==len(good) and len(samples)==len(check),'missing recheck')
    put(out/'positive.json',results);put(out/'negative.json',samples)
    return dict(version=version(),accepted=len(good),certified=len(results),full=sum(j['kind']=='full' for j in good),lemma=sum(j['kind']=='lemma'for j in good),
      failure_population=len(jobs)-len(good),failure_sample=len(samples),strata=len(strata),unexpected_passes=0,diagnostic_changes=sum(not x.get('same_feedback',True) for x in samples))
def verify_finances(db,rows,meters,batches,out,base):
    allocations={x['id']:int(x['units'])for x in rows if x['status']=='ok'}
    bill=audit_money.verify(rows,meters,batches,allocations)
    require(bill['differences']==0,'settlement')
    for b in batches:
        meta=read(base/'backup'/f"{b['id']:06}.json")
        require(meta['checked'] and meta['batch']==b['id'] and meta['n']==max(b['slots']),'backup batch')
        path=base/'backup'/f"{b['id']:06}.sqlite"
        if b['id']>len(batches)-3 or b['id']%50==0:require(path.is_file(),'absent retained backup')
        if path.exists():
            require(meta['sha']==fhash(path),'backup hash')
            with contextlib.closing(sqlitefile(path)) as clone:
                require(clone.execute('pragma quick_check').fetchone()[0]=='ok'and clone.execute('select count(*) from seats').fetchone()[0]==meta['n'],'restore verification')
    views=[];usage=list(db.execute('select * from usage order by id'));require(len(usage)==len(rows),'usage row count')
    for t,u in zip(rows,usage):
        rec=json.loads(t['answer']);sid=t['id'];ok=rec['valid']
        v=audit_money.parse_ok(rec['usage'])if ok else [0]*5
        require(tuple(u)==(sid,*v,rec['local_input'],rec['local_output'],rec['latency_s'],t['attempt']-1,rec['http']),'usage drift')
        views.append(dict(id=sid,p=t['p'],arm=t['arm'],r=t['r'],seat=t['i'],attempt=t['attempt'],retries=u['retries'],status=t['status'],http=rec['http'],duration=u['seconds'],
            prompt_tokens=v[0]+v[1]if ok else None,uncached=v[0]if ok else None,cached=v[1]if ok else None,completion_tokens=v[2]if ok else None,
            reasoning_tokens=v[3]if ok else None,total_tokens=v[4]if ok else None,cl100k_in=u['cl100k_in'],cl100k_out=u['cl100k_out'],
            cash_cny=format(D(allocations[sid])/10**10,'.10f')if ok else None,request_sha=t['reqsha'],response_sha=t['response_sha']))
    table(out/'calls.csv',views)
    return bill,views
def aggregate(views,summary):
    by=defaultdict(list)
    for t in views:by[t['p'],t['arm']].append(t)
    result=[]
    for row in summary:
        t=by[row['p'],row['arm']];valid=[u for u in t if u['status']=='ok']
        require(len(valid)==(8 if row['arm']=='prefix' else 12),'bad arm count')
        result.append(dict(**row,attempts=len(t),successful_seats=len(valid),retries=len(t)-len(valid),
            **{k:sum(v[k] for v in valid)for k in ('uncached','cached','completion_tokens','reasoning_tokens','total_tokens','cl100k_in','cl100k_out')},
            cost_cny=str(sum(D(v['cash_cny'])for v in valid)),seat_seconds=round(sum(v['duration']for v in t),6)))
    return result
def audit(base,qs,synthetic=False):
    require((base==ROOT/'live' and not synthetic) or (ROOT/'offline' in base.parents and synthetic),'audit mode')
    with exclusive(base):
        out=base/'audit';out.mkdir(exist_ok=True)
        complete=read(base/'INFERENCE_COMPLETE.json')
        if not (base/'DISPATCH_STOPPED').exists():
            # A durable completion already blocks every inference route. Rebuild only the
            # redundant local stop marker if the host died between the two final writes.
            require(complete['synthetic']==synthetic and complete['plan']==fhash(DATA/'plan.json')
                and complete['ledger']==fhash(base/'run.sqlite') and complete['selection']==fhash(base/'data/selection.json'),'not sealed')
            with contextlib.closing(sqlitefile(base/'run.sqlite')) as saved:
                require(saved.execute('pragma integrity_check').fetchone()[0]=='ok' and
                    saved.execute("select count(*) from seats where status='ok' and units is not null").fetchone()[0]==complete['valid']
                    and not saved.execute("select 1 from seats where status not in ('ok','failed')").fetchone(),'incomplete closure')
            put(base/'DISPATCH_STOPPED',dict(utc=utctime(),inference=sha(complete),recovered=True),locked=True)
        require(complete['synthetic']==synthetic and complete['plan']==fhash(DATA/'plan.json') and complete['ledger']==fhash(base/'run.sqlite')
            and complete['selection']==fhash(base/'data/selection.json') and read(base/'DISPATCH_STOPPED')['inference']==sha(complete),'unsealed evidence')
        require(not any((base/('run.sqlite'+x)).exists() for x in ('-wal','-shm','-journal')),'live database')
        with contextlib.closing(sqlitefile(base/'run.sqlite')) as db:
            db.row_factory=sqlite3.Row
            require(db.execute('pragma integrity_check').fetchone()[0]=='ok','ledger corrupt')
            rows,meters,batches=recorded(db,base)
            require(len(rows)==complete['attempts']==len(list((base/'request').glob('*.json')))==len(list((base/'answer').glob('*.json'))),'orphan receipts')
            replay=Replay(base,rows)
            summary,pairs,l1=check_schedule(base,qs,replay,rows)
            require(l1['seats']==complete['valid'] and len(batches)==complete['batches'],'coverage')
            put(out/'requests.json',replay.rec)
            l2,views=verify_finances(db,rows,meters,batches,out,base)
        require(D(l2['cash_cny'])==D(complete['high']) and D(complete['balance'])==D(meters[0]['summary_total'])-max(D(x['used'])for x in meters),'closing amount')
        table(out/'arms.csv',aggregate(views,summary))
        l3=lean_review(replay.jobs,out,1 if synthetic else 3)
        require(l3['certified']==l1['accepted'],'proof count')
        l4=paired_stats.compare(pairs)
        require(l4['differences']==0,'dual paired test disagreement')
        # Recompute team outcomes directly from the independent kernel index.
        fresh={tuple(z['tag'].split('.')[:2]) for z in read(out/'positive.json') if z['kind']=='full'}
        require(all(bool(s['solved'])==((s['p'],s['arm'])in fresh)for s in summary),'certificate outcome mismatch')
        prefix=len(qs)-len(pairs)
        l4['all_questions']={a:dict(solved=prefix+sum(row[a]for row in pairs),n=len(qs)) for a in ARMS}
        put(out/'paired.json',pairs);put(out/'statistics.json',l4)
        artifacts={p.name:fhash(p) for p in out.iterdir() if p.is_file() and p.suffix in ('.json','.csv')}
        result=dict(status='SYNTHETIC_PASS' if synthetic else 'STAGE3_ACCEPTANCE',live_data=not synthetic,scope=len(qs),eligible=len(pairs),
            layers=dict(inputs=l1,billing=l2,kernel=l3,statistics=l4),artifacts=artifacts,closure=sha(complete),plan=complete['plan'])
        dest=base/'SYNTHETIC_ONLY.json' if synthetic else ROOT/'STAGE3_ACCEPTANCE.json'
        put(dest,result,locked=True)
        return result
