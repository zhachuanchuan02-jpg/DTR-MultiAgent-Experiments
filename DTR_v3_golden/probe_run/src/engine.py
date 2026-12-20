"""Three independent problems at most. A question stays in its lane through its final arm."""
from protocol import *
from ledger import Guard,boundary,AUTH,CLOSED,STOP,BudgetStop
from leanpool import Pool
from concurrent.futures import ThreadPoolExecutor,as_completed
import sys,threading
def freeze_path(p):return DATA/'frozen'/(p+'.json')
def arm_path(p,a):return DATA/'blocks'/p/(a+'.json')
def round_path(p,a,r):return DATA/'rounds'/p/a/('%d.json'%r)
def load_snapshot(q):
    obj=read(freeze_path(q['id']))
    require(sha(obj['body'])==obj['sha'] and obj['body']['q']==q and not obj['body']['solved'],'snapshot invalid')
    return obj
def one(q,arm,g,pool,plan=None):
    p=q['id'];prefix=arm=='prefix'
    mask=resets(arm,plan)
    if prefix:
        origin=None;priv=[blank() for i in SEATS];c0=[]
    else:
        obj=load_snapshot(q);origin=obj['sha'];b=obj['body']
        require(origin==g.sched['origins'][p] and plan==g.sched['allocation'][p],'plan drift')
        priv=[blank() if i in mask else copy.deepcopy(b['priv'][i-1]) for i in SEATS]
        c0=copy.deepcopy(b['board'])
    board=[];events=[];barriers=[]
    for r in ([1,2] if prefix else [3,4,5]):
        if g.cancel.is_set():raise BudgetStop('another lane halted')
        items=[]
        for i in SEATS:
            peers=[] if prefix or arm.startswith('off') else [c for c in board if c['seat']!=i]
            items.append(fixed_request(q,r,i,priv[i-1],board if prefix else c0,peers,OPTIONS))
        requests=[x[0] for x in items]
        meta=dict(p=p,branch=arm,round=r,origin=origin,requests=[sha(x) for x in requests],
                  private_in=sha(priv),board_in=sha(board),frozen_in=sha(c0),reset=mask)
        dest=round_path(p,arm,r)
        if dest.exists():
            obj=read(dest);body=obj['body']
            require(obj['sha']==sha(body) and body['meta']==meta,'resume drift')
        else:
            st=utctime()
            responses=g.batch(q,arm,r,requests)
            require(len(responses)==4 and all(y['valid'] and y['request_sha']==sha(x) for x,y in zip(requests,responses)),'response mismatch')
            valid=utctime()
            fs=[]
            for i,(req,visible,public) in enumerate(items,1):
                prev=board[i-1] if board else None
                fs.append(pool.submit([p,arm,r,i],q,r,i,responses[i-1],visible,public,priv[i-1],prev))
            results=[f.result() for f in fs]
            es=[];nxt=[];cards=[]
            for e,a,c in results:
                e.update(peer_cards=(3 if r==2 or r>3 and arm.startswith('on') else 0))
                es.append(e);nxt.append(a);cards.append(c)
            body=dict(meta=meta,events=es,priv=nxt,board=cards,
                times=dict(begin=st,received=valid,verified=utctime()))
            put(dest,dict(sha=sha(body),body=body),locked=True)
        events.extend(body['events'])
        priv=body['priv'];board=body['board']
        barriers.append(dict(round=r,sha=sha(body),board_sha=sha(board),private_sha=sha(priv),requests=meta['requests']))
    solved=any(e['verified'] for e in events)
    if prefix:
        freeze=dict(q=q,priv=priv,board=board,events_sha=sha(events),barrier_sha=sha(barriers),solved=solved,
                    template_sha=sha(template(OPTIONS)),options=OPTIONS)
        origin=sha(freeze)
        put(freeze_path(p),dict(sha=origin,body=freeze),locked=True)
    else:require(load_snapshot(q)['sha']==origin,'snapshot mutation')
    doc=dict(p=p,arm=arm,origin=origin,barriers=barriers,reset=mask,solved=solved,
             events=events,decl_sha=q['decl_sha'])
    put(arm_path(p,arm),doc,locked=True)
    print(utctime(),'block',p,arm,'solved',solved,'verified',sum(e['verified'] for e in events),'facts',sum(bool((e['lemma'] or {}).get('ok')) for e in events),flush=True)
    return doc
def lane(p,g,pool,sched):
    try:
        if sched is None:
            one(QS[p],'prefix',g,pool)
        else:
            plan=sched['allocation'][p]
            for arm in plan['order']:one(QS[p],arm,g,pool,plan)
    except BaseException:
        g.cancel.set();raise
def phase(ids,g,pool,sched=None):
    with ThreadPoolExecutor(max_workers=3) as executor:
        batch=[executor.submit(lane,p,g,pool,sched) for p in ids]
        for f in as_completed(batch):f.result()
    phase_name='prefix' if sched is None else 'suffix'
    state=g.match(phase_name+'.all')
    print(utctime(),phase_name,'complete',state['n'],'cash',str(state['high']),flush=True)
    put(EV/(phase_name+'_reconciled.json'),{k:str(v) if isinstance(v,D) else v for k,v in state.items()})
def manifest():
    names=['base.py','bill.py','ledger.py','design.py','engine.py','protocol.py','verifier.py','leanpool.py']
    full=[ROOT/'src'/n for n in names]+[ROOT/'py',ROOT/'lean_env/runlean',ROOT/'lean_env/WorkerExact.lean',ROOT/'PROTOCOL.md',AUDIT/'fixtures.json',AUDIT/'guard_tests.json']
    return dict(questions=QS,inputs=INPUTS,model='step-5',options=OPTIONS,template=sha(template(OPTIONS)),arms=ARMS,lanes=3,
                seats=4,prefix=2,suffix=3,hard_cny=45,stop_cny=41,sources={str(f.relative_to(ROOT)):fhash(f) for f in full})
def launch():
    boundary()
    plan=read(AUTH)
    require(sha(manifest())==plan['sha']==sha(plan['body']),'run drift')
    require(not (EV/'inference_complete.json').exists(),'experiment already complete')
    print(utctime(),'starting lean workers',flush=True)
    with Pool(2) as pool, Guard() as g:
        print(utctime(),'ready',g.start['used'],flush=True)
        if not (DATA/'selection.json').exists():
            phase(list(QS),g,pool)
            put(DATA/'selection.json',selection(),locked=True)
        s=read(DATA/'selection.json');g.plan(s)
        print(utctime(),'frozen suffix schedule',s['selected'],'eligible',s['unsolved'],flush=True)
        phase(s['selected'],g,pool,s)
        require(not g.permits,'unused permits')
        n,f,counts,held=g.local()
        require(n==128+72*len(s['selected']) and held==0,'missing requests')
        put(EV/'inference_complete.json',dict(utc=utctime(),valid=n,failures=f,selection=fhash(DATA/'selection.json'),precommit=fhash(AUTH)),locked=True)
        put(STOP,dict(utc=utctime(),status='DISPATCH_STOPPED',reason='all authorised seats complete'),locked=True)
        print(utctime(),'DISPATCH_STOPPED',n,f,flush=True)
if __name__=='__main__':
    if sys.argv[1:]==['prepare']:
        x=manifest()
        require(not CLOSED.exists() and not STOP.exists(),'gate closed')
        put(AUTH,dict(utc=utctime(),sha=sha(x),body=x),locked=True)
        print('precommit',sha(x))
    elif sys.argv[1:]==['probe16']:
        try:launch()
        except Exception as exc:
            detail=str(exc) if isinstance(exc,(BudgetStop,ValueError)) and re.fullmatch(r'[A-Za-z0-9 _.-]{1,120}',str(exc)) else ''
            import traceback
            stack=[(Path(x.filename).name,x.lineno,x.name) for x in traceback.extract_tb(exc.__traceback__)]
            report=dict(utc=utctime(),failure=type(exc).__name__,problem=detail,stack=stack)
            append(LOG/'stops.jsonl',report);print(report,flush=True)
            sys.exit(1)
    else:raise SystemExit('use prepare or probe16')
