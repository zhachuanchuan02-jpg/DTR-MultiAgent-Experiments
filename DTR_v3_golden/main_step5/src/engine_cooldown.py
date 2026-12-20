"""Three independent problems at most. A question stays in its lane through its final arm."""
from protocol import *
from ledger_receipts import Guard as ReceiptGuard,boundary,AUTH,CLOSED,STOP,BudgetStop
from leanpool_both import Pool
from concurrent.futures import ThreadPoolExecutor,as_completed
import sys,threading
class Guard(ReceiptGuard):
    def __enter__(self):
        z=super().__enter__()
        throttle=rows(LOG/'throttle.jsonl') if (LOG/'throttle.jsonl').exists() else []
        if throttle and throttle[-1]['limit']==2:
            self.cool_count=0;self.cool_until=time.monotonic()+100;self.burst=0
            append(LOG/'cool_resume.jsonl',dict(utc=utctime(),after_wave=throttle[-1]['wave'],limit=2,min_successful_batches=6,wait_seconds=100))
        return z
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
            peers=[] if prefix or branch(arm).startswith('off') else [c for c in board if c['seat']!=i]
            items.append(fixed_request(q,r,i,priv[i-1],board if prefix else c0,peers,OPTIONS,arm.startswith("rep_")))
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
                e.update(peer_cards=(3 if r==2 or r>3 and branch(arm).startswith('on') else 0))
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

    return doc
from ledger_receipts import price,DB
def update(g,tag):
    with g.lock:
        n,f,v,held=g.local()
        cash=g.peak-D(g.start['used'])
        tstart=datetime.datetime.fromisoformat(g.start['utc'])
        elapsed=(datetime.datetime.now(datetime.timezone.utc)-tstart).total_seconds()
    target=len(g.sched['selected']) if g.sched else 150
    rep=len(g.sched['repeated']) if g.sched else 18
    maximum=2560+120*(target+rep)
    estimate=(maximum-n)*elapsed/max(n,1)/3600 if n else 10.9
    if g.sched:
        pref=320;eligible=len(g.sched['unsolved'])
    else:
        fs=list((DATA/'frozen').glob('*.json'));pref=len(fs)
        eligible=sum(not read(x)['body']['solved'] for x in fs)
    completed=[];reps=[]
    if g.sched:
        completed=[p for p in g.sched['selected'] if all(arm_path(p,a).exists() for a in ARMS)]
        reps=[p for p in g.sched['repeated'] if all(arm_path(p,'rep_'+a).exists() for a in ARMS)]
    # Mask individual doses throughout progress reporting.
    dead=sum(not any(read(arm_path(p,a))['solved'] for a in ARMS) for p in completed)
    d=len(completed);u=utctime()
    desc=(str(dead)+'/'+str(d)+'，'+format(100*dead/d,'.2f')+'%') if d else '待完整十臂结果'
    body=f"""# DTR v3 主实验进度

{u}　{tag}

- 前缀已冻结 {pref}/320 题，未解 {eligible} 题。
- 完整十臂已完成 {d}/{target} 题，十臂全败 {desc}。
- 完整重跑已完成 {len(reps)}/{rep} 个块。
- 已收到 {n:,} 条有效响应，另有 {f} 次失败。服务端用量累计 {v[-1]/1e6:.6f} 百万 token。
- 实扣高水位增加 {cash:.4f} 元，用量折算 {price(v):.4f} 元，当前占款 {held/1e6:.3f} 元。
- 按当前速度估算，推理还需约 {estimate:.2f} 小时，另计离线复核。前缀结束前按最多 150 题估算。
- 本次仅运行主池。此处不披露各剂量排名。
"""
    path=ROOT/'PROGRESS.md';tmp=ROOT/'tmp/progress.tmp'
    tmp.write_text(body);os.replace(tmp,path)
    append(LOG/'progress.jsonl',dict(utc=u,stage=tag,prefix=pref,eligible=eligible,done=d,dead=dead,repeats=len(reps),cash=str(cash),tokens=v[-1],ok=n,failures=f,eta_h=round(estimate,3)))
    print(u,tag,'prefix',pref,'completed',d,'repeat',len(reps),'cash',str(cash),'tokens',v[-1],flush=True)
def lane(p,g,pool,sched,stage):
    try:
        if stage=='prefix':
            one(QS[p],'prefix',g,pool)
        else:
            plan=sched['allocation'][p]
            for arm in plan[stage]:one(QS[p],arm,g,pool,plan)
        with g.status_lock:
            g.completed[stage].add(p)
            n=len(g.completed[stage])
            if n%25==0 or stage=='repeat' and n%6==0:update(g,{'prefix':'前缀筛选','main':'主实验','repeat':'完整重复'}[stage])
    except BaseException:
        g.cancel.set();raise
def phase(ids,g,pool,stage,sched=None):
    g.phase=stage
    with ThreadPoolExecutor(max_workers=3) as ex:
        batch=[ex.submit(lane,p,g,pool,sched,stage) for p in ids]
        for f in as_completed(batch):f.result()
    z=g.match(stage+'.all')
    put(EV/(stage+'_reconciled.json'),{k:str(v) if isinstance(v,D) else v for k,v in z.items()})
    print(utctime(),stage,'complete',z['n'],'cash',str(z['high']),flush=True)
def manifest():
    names=['base.py','bill.py','ledger.py','design.py','engine.py','protocol.py','verifier.py','leanpool.py','preflight.py','guard_tests.py']
    files=[ROOT/'src'/n for n in names]+[ROOT/'py',ROOT/'lean_env/runlean',ROOT/'lean_env/WorkerExact.lean',ROOT/'PROTOCOL.md',EV/'offline_tests.json',EV/'guard_tests.json']
    return dict(**locked_design(),model='step-5',template=sha(template(OPTIONS)),
        sources={str(p.relative_to(ROOT)):fhash(p) for p in files})
def validate():
    boundary()
    import echo_guard
    echo_guard.lock_check()
    extra=EV/'io_read_limit.json'
    require(fhash(extra)==(EV/'io_read_limit.sha256').read_text().split()[0],'additional I/O record')
    for key,value in read(extra)['files'].items():require(fhash(ROOT/key)==value,'I/O record mismatch')
    matcher=EV/'matcher_boundary.json'
    require(fhash(matcher)==(EV/'matcher_boundary.sha256').read_text().split()[0],'matcher record')
    for key,value in read(matcher)['files'].items():require(fhash(ROOT/key)==value,'matcher update')
    record=EV/'empty_policy.json'
    require(fhash(record)==(EV/'empty_policy.sha256').read_text().split()[0],'receipt record')
    for key,value in read(record)['files'].items():require(fhash(ROOT/key)==value,'receipt policy drift')
    cooldown=EV/'cooldown_policy.json'
    require(fhash(cooldown)==(EV/'cooldown_policy.sha256').read_text().split()[0],'cooldown record')
    for key,value in read(cooldown)['files'].items():require(fhash(ROOT/key)==value,'cooldown update')
    plan=read(AUTH)
    require(fhash(AUTH)==(DATA/'plan.sha256').read_text().split()[0] and sha(manifest())==sha(plan['body'])==plan['sha'],'plan drift')
    require(not (EV/'inference_complete.json').exists(),'complete')
def launch():
    validate()
    print(utctime(),'main initialization',flush=True)
    with Pool(2) as pool,Guard() as g:
        update(g,'账本已核对')
        if not (DATA/'selection.json').exists():
            phase(list(QS),g,pool,'prefix')
            put(DATA/'selection.json',selection(),locked=True)
        s=read(DATA/'selection.json')
        g.plan(s);update(g,'前缀完成，入组名单已锁定')
        phase(s['selected'],g,pool,'main',s)
        update(g,'主实验所有入组题已完成')
        phase(s['repeated'],g,pool,'repeat',s)
        n,f,v,held=g.local()
        require(not g.permits and not held and n==2560+120*(len(s['selected'])+len(s['repeated'])),'quota mismatch')
        put(EV/'inference_complete.json',dict(utc=utctime(),valid=n,failures=f,selection=fhash(DATA/'selection.json'),plan=fhash(AUTH)),locked=True)
        put(STOP,dict(utc=utctime(),status='DISPATCH_STOPPED',reason='all authorised seats complete'),locked=True)
        update(g,'推理已停发，进入四层复核')
def entry():
    if sys.argv[1:]==['prepare']:
        require(not CLOSED.exists() and not STOP.exists() and not DB.exists(),'gate closed')
        m=manifest()
        put(AUTH,dict(utc=utctime(),sha=sha(m),body=m),locked=True)
        h=DATA/'plan.sha256';h.write_text(fhash(AUTH)+'  plan.json\n');h.chmod(0o400)
        validate();print('locked',fhash(AUTH))
    elif sys.argv[1:]==['main']:
        try:launch()
        except Exception as exc:
            detail=str(exc) if isinstance(exc,(BudgetStop,ValueError)) and re.fullmatch(r'[A-Za-z0-9 _.-]{1,120}',str(exc)) else ''
            import traceback
            stack=[(Path(x.filename).name,x.lineno,x.name) for x in traceback.extract_tb(exc.__traceback__)]
            x=dict(utc=utctime(),failure=type(exc).__name__,problem=detail,stack=stack)
            append(LOG/'stops.jsonl',x);print(x,flush=True);sys.exit(1)
    else:raise SystemExit('use prepare or main')
if __name__=='__main__':entry()
