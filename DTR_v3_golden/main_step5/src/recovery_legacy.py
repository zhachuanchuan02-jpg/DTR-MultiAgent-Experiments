"""Reproduce historical index members from redundant tables, without original paths.
Only bit-for-bit matches are eligible. Old process IDs/timing and torn logs are never inferred.
"""
from recovery_statistics import *
import certificates
H=index()
DST=OUT/'reproduced_22214'/'bit_identical'
def write(name,text):
    require(sha(text)==H['checkpoint_22214/'+name],'historical bytes differ: '+name)
    path=DST/name;path.parent.mkdir(exist_ok=True,parents=True)
    if not path.exists():
        with path.open('x') as file:file.write(text)
        path.chmod(0o400)
    require(fhash(path)==H['checkpoint_22214/'+name],'member changed')
def jl(data):return ''.join(canonical(t)+'\n' for t in data)
def bound(attempts):
    records=sorted([[r['p'],r['arm'],int(r['r']),int(r['seat']),int(r['id']),r['request_sha'],r['response_sha']] for r in attempts if r['valid']=='1'])
    old=csvrows(ANA/'missing_seats.csv')
    require(len(records)==22214 and len(attempts)==22312 and len(old)==506,'old records')
    m=dict(status='DISPATCH_STOPPED',effective=len(records),cohort_sha=sha(records),remaining=len(old),attempt_ceiling=len(attempts),
        by_question=dict(Counter(r['p'] for r in old)),pending_hash=fhash(ANA/'missing_seats.csv'),source=fhash(ROOT/'src/resume_manifest.py'),
        pending_scope='repeat_only',stage3=0,paid=0)
    write('audit/resume_boundary.json',canonical(m)+'\n')
def requests():
    sel=selection();qs=read(DATA/'plan.json')['body']['questions']
    attempts=csvrows(ANA/'calls.csv');bound(attempts)
    by=defaultdict(list);closed=[];open_records={}
    for t in sorted(attempts,key=lambda x:int(x['id'])):
        by[t['p'],t['arm'],int(t['r']),int(t['seat'])].append(t)
    for p,a in all_experiments():
        pre=a=='prefix';q=qs[p]
        if pre:pr=[replay.blank() for _ in S];frozen=[];origin=None
        else:
            state=read(DATA/'frozen'/(p+'.json'))['body'];origin=sha(state);frozen=state['board']
            clear=set(sel['allocation'][p]['mask_order'][:int(a[-1])]);pr=[replay.blank() if i in clear else v for i,v in enumerate(state['priv'],1)]
        cards=[]
        for r in ([1,2] if pre else [3,4,5]):
            path=folder(p,a)/f'{r}.json'
            if not path.exists():break
            member=str(path.relative_to(ROOT));body=read(path)['body']
            if member in H:require(fhash(path)==H[member],'old round changed')
            for i in S:
                key=p,a,r,i
                if key not in by:continue
                xs=by.pop(key);ev=body['events'][i-1]
                old=cards if pre else frozen
                fresh=[t for t in cards if t['seat']!=i] if core(a).startswith('on') and r>3 else []
                msg,vis,pub=replay.request(q,r,i,pr[i-1],old,fresh,a.startswith('rep_'))
                require(all(sha(msg)==x['request_sha']==ev['req_sha'] for x in xs),'request anchor')
                common=dict(p=p,a=a,r=r,i=i,seat_ids=[int(x['id']) for x in xs],request_sha=sha(msg),origin=origin,
                   private_in=sha(pr[i-1]),old_board=sha(old),new_board=sha(fresh),visible=sorted(vis),peer_cards=(3 if r==2 else len(fresh)))
                good=[int(x['id']) for x in xs if x['valid']=='1']
                if member in H:
                    require(len(good)==1,'completed scope')
                    closed.append(dict(**common,reply_sha=ev['reply_sha'],verified=ev['verified']))
                else:open_records[key]=dict(**common,valid=good,barrier_complete=False,scored=False)
            pr=body['priv'];cards=body['board']
    require(not by and len(closed)==22208 and len(open_records)==12,'trial coverage')
    write('audit/open_requests.jsonl',jl([open_records[k] for k in sorted(open_records)]))
    write('audit/request_replay.jsonl',jl(closed))
    print('Recovered byte-identical 22,208 replay records, 12 open slots, 22,214-seat resume digest')
def cases(with_results):
    tags={s.split('/')[2]+'.'+s.split('/')[3]+'.'+Path(s).stem for s in H if s.startswith('data/rounds/') and s.endswith('.json')}
    tasks=[j for j in rows(DR/'clean_jobs.jsonl') if j['case']['tag'].rsplit('.',1)[0][:-1] in tags]
    require(len(tags)==5552 and len(tasks)==11584,'wrong cohort')
    write('audit/clean_jobs.jsonl',jl(tasks))
    qs=read(DATA/'plan.json')['body']['questions']
    shards=certificates.batches(tasks)
    extras=[]
    for j in tasks:
        if not j.get('inline'):continue
        z=j['inline'];c=j['case']
        extras.append(dict(case=dict(tag=z['tag'],scope=c['scope'],spec=c['spec'],code=z['code'],names=['DtrGoal'])))
    require(len(shards)==8 and len(extras)>=2,'historical partition')
    shards.append(extras)
    if with_results:
        wins(True)
        # Match fresh clean outputs by tag, preserving their exact bytes. No invented process files.
        reports={};fixture=None
        for f in sorted((DR/'kernel').glob('shard_*/output.jsonl')):
            lines=f.read_text().splitlines(keepends=True)
            if fixture is None:fixture=lines[:5]
            require(lines[:5]==fixture,'fixture output drift')
            for line in lines[5:]:
                tag=json.loads(line)['tag'];require(tag not in reports,'duplicate report');reports[tag]=line
        cert={x['tag']:x for x in rows(DR/'certified.jsonl')};old=[]
    for j,group in enumerate(shards):
        sub=f'audit/kernel/shard_{j:03d}/'
        data=[certificates.with_header(x,qs) for x in certificates.fixtures()+[z['case'] for z in group]]
        if j>=6:write(sub+'input.jsonl',jl(data))
        else:require(sha(jl(data))==H[sub+'input.jsonl'],'old main shard')
        if not with_results:continue
        order=[z['case']['tag'] for z in group];content=''.join(fixture+[reports[t] for t in order])
        if j>=6:write(sub+'output.jsonl',content)
        else:require(sha(content)==H[sub+'output.jsonl'],'old recompile differed')
        if j<8:old.extend(dict(cert[t],shard=j) for t in order)
    if with_results:
        write('audit/certified.jsonl',jl(sorted(old,key=lambda x:x['tag'])))
        keys={j['case']['tag'].removesuffix('-inline') for j in extras}
        z=read(DR/'declaration_checks.json')
        write('audit/declaration_checks.json',canonical({k:z[k] for k in keys})+'\n')
    print('Reassembled old kernel inputs',len(tasks),'output hashes checked',with_results)
if __name__=='__main__':
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'],'must be locked')
    requests();cases('--certified' in sys.argv)
