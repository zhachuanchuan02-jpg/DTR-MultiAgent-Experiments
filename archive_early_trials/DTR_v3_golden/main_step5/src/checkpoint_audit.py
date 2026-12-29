"""Limited-scope offline audit of the genuine 22214-receipt checkpoint.
Never emits a final gate, treats a missing response as a loss, or writes a round.
"""
from common import *
import replay,isolation,edge,allocate_b,money,traffic
from shutil import copyfile
BASE=ROOT/'checkpoint_22214'
V=BASE/'audit';OUT=BASE/'analysis'
def check():
    stop=read(ROOT/'DISPATCH_STOPPED')
    require(stop==read(BASE/'STOP_RECORD.json') and stop['temporary'] and not stop['gate'],'not the disclosed pause')
    require(fhash(LOG/'main.sqlite')==stop['ledger'] and fhash(LOG/'cost.jsonl')==stop['cost'],'checkpoint changed')
    require(fhash(DATA/'selection.json')==stop['schedule'] and fhash(DATA/'plan.json')==stop['plan'],'locked input')
    return stop
def cohort():
    s=selection();rep=[p for p in s['repeated'] if all((DATA/'blocks'/p/(a+'.json')).exists() for a in s['allocation'][p]['repeat'])]
    require(len(rep)==13,'unexpected repeat count')
    return {**s,'repeated':rep}
def included():
    ps=set(cohort()['repeated'])
    for p,a in all_experiments():
        if a.startswith('rep_') and p not in ps:continue
        yield p,a
def dump(fp,items):
    fp.write_text(''.join(canonical(x)+'\n' for x in items))
def inputs():
    stop=check()
    rr=replay.Replay(partial=True);rr.run()
    require(len(rr.rec)==22208 and len(rr.seen)==22298,'expected closed rounds only')
    s=selection();loose=[];pending=[]
    for key,trials in sorted(rr.seats.items()):
        if not trials or all(y['id'] in rr.seen for y in trials):continue
        p,a,r,i=key
        require(not any(y['id'] in rr.seen for y in trials) and a=='rep_on4' and (p,r) in [('M151',3),('M153',5)] or (p,a,r)==('M147','rep_on0',5),'unexpected open round')
        require(not (folder(p,a)/f'{r}.json').exists(),'should be a closed barrier')
        q=rr.qs[p];base=read(DATA/'frozen'/(p+'.json'));fl=base['body'];out=fl['board']
        require(s['origins'][p]==base['sha']==sha(fl) and not fl['solved'] and a in s['allocation'][p]['repeat'],'fork')
        mask=s['allocation'][p]['mask_order'][:int(a[-1])]
        if r>3:
            prev=read(folder(p,a)/f'{r-1}.json');t=prev['body']
            require(prev['sha']==sha(t) and t['meta']['branch']==a and t['meta']['origin']==base['sha'],'prior round')
            private=t['priv'][i-1];peer=[m for m in t['board'] if m['seat']!=i]
        else:private=replay.blank() if i in mask else fl['priv'][i-1];peer=[]
        msg,visible,pub=replay.request(q,r,i,private,out,peer,True)
        valid=[]
        for x in trials:
            ans=json.loads(x['answer'])
            require(x['request']==canonical(msg) and x['reqsha']==sha(msg)==ans['request_sha'] and x['response_sha']==sha(ans),'open wire mismatch')
            require(ans['local_input']==sum(replay.nt(k['content']) for k in msg['messages']) and ans['local_output']==replay.nt(ans.get('content','')),'tiktoken')
            if x['status']=='ok':
                require(ans['model']=='step-5' and ans['http']==200 and ans['valid'],'wrong receipt')
                valid.append(x['id'])
            else:require(x['status']=='failed' and not ans['valid'] and ans['http']==403,'missing seat disposition')
            rr.seen.add(x['id'])
        require(len(valid)<=1 and (not valid or valid==[trials[-1]['id']]),'double success')
        row=dict(p=p,a=a,r=r,i=i,seat_ids=[y['id'] for y in trials],valid=valid,request_sha=sha(msg),origin=base['sha'],private_in=sha(private),
            old_board=sha(out),new_board=sha(peer),peer_cards=len(peer),visible=sorted(visible),barrier_complete=False,scored=False)
        loose.append(row)
        if valid:pending.append(row)
    require(len(pending)==6 and len(loose)==12 and rr.seen==set(range(1,stop['attempts']+1)),'open coverage')
    db=dbopen();first={};crossed=Counter()
    for x in db.execute('select id,p,arm,r,i,request from seats order by id'):
        p,a=x['p'],x['arm'];q=rr.qs[p];body=json.loads(x['request'])['messages'][1]['content']
        require(q['id']==p and replay.decl(q) in body and not re.search(r'(stage2_pool|stage3_heldout|verified_witnesses|witness_lines|DTR_v[123]|FormalMATH|Lean.Workbook|miniF2F)',body,re.I),'not a Stage 2 prompt')
        first.setdefault((p,a),x['id']);crossed[phase(a)]+=1
    for p in s['selected']:
        for h in ['main','repeat']:
            a0=[a for n,a in sorted((t,a) for (q,a),t in first.items() if p==q and phase(a)==h)]
            require(a0==s['allocation'][p][h][:len(a0)] and (h=='repeat' or len(a0)==10),'order')
    db.close()
    require(isolation.check_old()=={'DTR_v3_golden':111,'probe_run':333},'legacy metadata')
    dump(V/'request_replay.jsonl',rr.rec);dump(V/'open_requests.jsonl',loose);dump(V/'clean_jobs.jsonl',rr.jobs)
    out=dict(rr.out);out.update(status='INTERIM',wire_checks=len(rr.seen),barrier_responses=len(rr.rec),all_valid=len(rr.rec)+len(pending),
         incomplete_rounds=3,missing_at_started_rounds=6,not_yet_started=500,claims=len(rr.jobs),other_pools=0,probe=0,heldout=0,
         request_disagreements=0,phase_attempts=dict(crossed),former_seals=isolation.check_old(),closed_barrier_sha=fhash(V/'request_replay.jsonl'),open_records_sha=fhash(V/'open_requests.jsonl'))
    put(V/'replay.json',out);put(OUT/'InputIsolation.json',out)
    signal('checkpoint requests',len(rr.seen),'known valid',out['all_valid'],'independent sources',len(rr.jobs))
def accounts():
    stop=check()
    import review_checkpoint
    from checkpoint_settlement import extra
    ending=extra()
    review_checkpoint.snapshot(ending)
    path=ROOT/'work/pause_22312'
    snap=read(path/'snapshot.json')
    for f in path.iterdir():
        if f.suffix=='.csv':copyfile(f,OUT/f.name)
    copyfile(path/'statsA.json',V/'statsA.json')
    db=dbopen();meters=rows(LOG/'cost.jsonl')
    require(meters==[dict(json.loads(t[1]),idx=t[0]) for t in db.execute('select id,body from meters order by id')],'independent cost path')
    rc=edge.verify(db,meters,False);b=allocate_b.verify(db,OUT,V,ending)
    first=meters[0];stop_read=meters[-1]
    for e in ending:
        require(all(e[j]==stop_read[j] for j in [*money.KEYS,'failed_calls','success_calls','total_calls','summary_total']),'additional usage')
    branch=[D(e['used']) for e in meters+ending]
    delta=max(branch)-D(first['used'])
    require(delta==D(snap['account_cash']['all_increment']),'closing cash')
    supplement=dict(sha=fhash(V/'delayed_settlement.json'),count=len(ending),post_stop_increment=str(max(branch)-D(stop_read['used'])),first=ending[0]['utc'],last=ending[-1]['utc'])
    meters=meters+ending
    require(D(b['pending'])==D(snap['allocation']['tail_cny']),'tail')
    expected={i for v in rows(V/'request_replay.jsonl')+rows(V/'open_requests.jsonl') for i in v['seat_ids']}
    records=csvrows(OUT/'calls.csv')
    require(expected=={int(t['id']) for t in records}==set(range(1,stop['attempts']+1)),'all attempts')
    comp={};pay=Counter();seen=set();calls=defaultdict(list);by=defaultdict(Counter);tagged=set(included())
    tag=('prompt_tokens','uncached','cached','completion_tokens','reasoning_tokens','total_tokens','cl100k_input','cl100k_output')
    for t,row in zip(records,db.execute('select s.*,u.* from seats s join usage u using (id) order by s.id')):
        i=row['id'];p=row['p'];a=row['arm'];r=row['r'];seat=row['i']
        require((i,p,a,r,seat,row['reqsha'],row['response_sha'],row['code'])==(int(t['id']),t['p'],t['arm'],int(t['r']),int(t['seat']),t['request_sha'],t['response_sha'],int(t['http'])),'ledger mismatch')
        x=json.loads(row['answer'])
        require(row['seconds']==float(t['latency_s']) and row['visible_in']==int(t['cl100k_input']) and row['visible_out']==int(t['cl100k_output']),'time/visible mismatch')
        require(comp.setdefault((p,a,r,seat),row['reqsha'])==row['reqsha'],'retry mutation')
        c=by[p,a];c['attempts']+=1;calls[p,a,r].append(t)
        if row['status']=='ok':
            k=p,a,r,seat;require(k not in seen and x['valid'],'duplicate');seen.add(k)
            vals=[row['prompt'],row['prompt']-row['cached'],row['cached'],row['completion'],row['reasoning'],row['total'],row['visible_in'],row['visible_out']]
            require(vals==[int(t[z]) for z in tag] and vals[0]+vals[3]==vals[5] and x['usage']['total_tokens']==vals[5],'token mismatch')
            c.update(dict(zip(tag,vals)));c['received']+=1
            c['posted_cny']+=D(t['cash_cny']);c['with_estimate_cny']+=D(t['accrued_cny'])
        else:require(t['cash_cny']=='0' and not t['total_tokens'] and not x['valid'],'failed seat not excluded')
    scales=[];subs=defaultdict(Counter)
    for p,a in all_experiments():
        c=by[p,a];cap=8 if a=='prefix' else 12
        allcost={k:c[k] for k in ('attempts','received',*tag,'posted_cny','with_estimate_cny')}
        row=dict(p=p,arm=a,phase=phase(a),paired=int((p,a) in tagged),barrier_complete=int((DATA/'blocks'/p/(a+'.json')).exists()),quota=cap,missing=cap-c['received'],**allcost)
        scales.append(row);subs[p].update(dict(quota=cap,missing=cap-c['received'],**allcost))
    table(OUT/'all_arms.csv',scales)
    table(OUT/'all_questions.csv',[dict(p=p,**dict(x)) for p,x in sorted(subs.items())])
    all_tokens=[sum(x[k] for x in subs.values()) for k in ['uncached','cached','completion_tokens','reasoning_tokens','total_tokens']]
    latest=meters[-1];begin=meters[0]
    require(all_tokens==snap['account_counts']['token_totals']==[latest[k]-begin[k] for k in money.KEYS],'provider usage')
    require(len(seen)==stop['valid'] and sum(t['missing'] for t in scales)==stop['missing'],'quota confusion')
    require(sum(x['posted_cny'] for x in subs.values())==D(snap['account_cash']['billed']),'cash exact')
    require(len([v for v in scales if v['barrier_complete'] and v['phase']=='repeat'])==136,'partial arm count')
    db.close()
    put(V/'ledgerB.json',dict(unposted_estimate=b['pending'],status='INTERIM',allocation=b,checkpoints=rc))
    primary=dict(cash=snap['account_cash'],counts=snap['account_counts'],guard=snap['guard'],allocation=snap['allocation'])
    put(OUT/'BillingAudit.json',dict(status='INTERIM',A=primary,supplement=supplement,independent=b,unresolved=stop['missing'],valid=len(seen),
        matched_repeats=snap['paired'],valid_unpaired=snap['unpaired_but_billed'],token_differences=0,cash_differences=0,denials=rc))
    times=traffic.occupancy([(v['start'],v['end']) for v in records])
    require(max(map(int,times))<=12,'inflight cap')
    table(OUT/'missing.csv',[t for t in scales if t['missing']])
    signal('checkpoint accounting',len(seen),'unreceived',sum(t['missing'] for t in scales),'attempts',len(records),'call window audit',b)
if __name__=='__main__':{'inputs':inputs,'accounts':accounts}[sys.argv[1]]()
