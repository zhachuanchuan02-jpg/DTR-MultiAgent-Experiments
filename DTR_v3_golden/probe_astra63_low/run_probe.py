#!/usr/bin/env python3
"""Two question lanes, four concurrent seats per barrier. No live calls in --dry-run."""
import sys
sys.dont_write_bytecode=True
import argparse,threading,concurrent.futures as cf,queue,signal
from contextlib import nullcontext
from protocol import *
from run_smoke import (BAN,BASE,SM,STOP,CALLS,heartbeat,execute,guard,replay,SMOKE,
                       argv,five,FIELDS,MODEL)
from certify import Worker,check_version
PROGRESS=ROOT/'PROGRESS.md'
FROZEN=DATA/'frozen'
ROUNDS=DATA/'rounds'
STAGE=DATA/'stage.json'
END=DATA/'end.json'
PLAN=DATA/'selection.json'
SLOW=DATA/'single_lane.json'
def seal_config():
    return dict(model=MODEL,unit=UNIT,questions_sha=sha(QS),argv=argv(False),files={
        k:fhash(ROOT/k) for k in ('protocol.py','verifier.py','design.py','core.py','run_smoke.py',
                                 'run_probe.py','lean_env/WorkerExact.lean','lean_env/runlean')})
def key(p,a,r,i):return f'{p}-{a}-r{r}-s{i}'
def rd(p,a,r):return ROUNDS/f'{p}-{a}-{r}.json'
def fr(p):return FROZEN/(p+'.json')
def freeze(p,private,board,history):
    body=dict(p=p,decl_sha=QS[p]['decl_sha'],private=private,board=board,
              history=[sha(x) for x in history],solved=any(e['verified'] for u in history for e in u['events']))
    return dict(body=body,sha=sha(body))
def select():
    files={p:read(fr(p)) for p in QS}
    for p,x in files.items():
        require(x['sha']==sha(x['body']) and x['body']['decl_sha']==QS[p]['decl_sha'],'snapshot drift')
    lost=[p for p,x in files.items() if not x['body']['solved']]
    return dict(unsolved=lost,allocation=allocation(lost),origins={p:x['sha'] for p,x in files.items()})
def initial(p,arm,plan):
    if arm=='prefix':return [blank() for _ in SEATS],[],None
    x=read(fr(p))
    require(sha(x['body'])==x['sha']==plan['origins'][p],'snapshot change')
    cleared=resets(arm,plan['allocation'][p])
    return [blank() if i in cleared else v for i,v in enumerate(x['body']['private'],1)],x['body']['board'],x['sha']
def prompt_for(p,a,r,i,priv,old,board):
    peers=[c for c in board if c['seat']!=i] if a.startswith('on') else []
    require(len(peers)==(3 if r>=4 and a.startswith('on') else 0),'peer boundary')
    m,visible,public=fixed_request(QS[p],r,i,priv[i-1],board if a=='prefix' else old,peers,OPTIONS)
    text=BAN+m[0]['content']+'\n\n'+m[1]['content']
    meta=dict(kind='seat',question=p,arm=a,round=r,seat=i,decl_sha=QS[p]['decl_sha'],
              role=QS[p]['assignment']['roles'][i-1],new_peers=[x['seat'] for x in peers],
              input_local=count(text),unit=UNIT)
    return text,meta,visible,public
def response(b):
    return dict(content=b['text'],request_sha=b['request_sha'],finish=b['finish_reasons'])
def process(worker,p,a,r,i,req,b,priv,board):
    text,meta,visible,public=req
    e,new,c=solve_and_card(worker,QS[p],r,i,response(b),visible,public,priv[i-1],board[i-1] if board else None)
    e.update(meta,attempt=b['key'],usage=b['usage'],output_local=count(b['text']),
             elapsed_ns=b['elapsed_ns'],tool_count=b['tool_count'],five_tag=parse(b['text'])['compliant'],
             truncated=b['truncated'])
    return e,new,c
def barrier(items,origin):
    return dict(origin=origin,events=[x[0] for x in items],priv=[x[1] for x in items],board=[x[2] for x in items])
def progress():
    docs=[read(x) for x in ROUNDS.glob('*.json')]
    solved=sum(read(fr(p))['body']['solved'] for p in QS if fr(p).exists())
    prefix=sum(fr(p).exists() for p in QS)
    suffix=sum(all(rd(p,a,5).exists() for a in ARMS) for p in QS)
    samples=[read(BASE)]+[read(x) for x in (DATA/'quota').glob('*.json')]
    s=max(samples,key=lambda x:x['timestamp'])
    count_ok=sum(len(x['events']) for x in docs)
    total=sum(read(x)['usage']['total_tokens'] or 0 for x in CALLS.glob('*/receipt.json'))
    sec=time.time()-read(STAGE)['start']
    write(PROGRESS,f"""# Astra 6.3 low 进度

更新于 {now()}。{'额度停发' if STOP.exists() else '已结束' if END.exists() else '检查点'}。

| 前缀完成 | 前缀解出 | 六档完成题 | 已验席位 | 已返回总 token（含心跳与冒烟） | 周占用 | 墙钟时间 |
|---:|---:|---:|---:|---:|---:|---:|
| {prefix}/16 | {solved} | {suffix} | {count_ok} | {total} | {s['used_percent']}% | {sec:.1f} 秒 |
""")
class Runner:
    def __init__(self):
        self.halt=threading.Event()
        self.pause=threading.Event()
        self.slow=threading.Event()
        if SLOW.exists():self.slow.set()
        self.pool=queue.Queue()
        self.lane=threading.Lock()
    def seat(self,p,a,r,i,req):
        name=key(p,a,r,i)
        for j in range(4):
            require(not self.halt.is_set(),'dispatch stopped')
            attempt=name+f'-{j}'
            b=execute(attempt,req[0],dict(req[1],attempt=j))
            pin(CALLS/attempt/'metrics.json',dict(**req[1],attempt=j,usage=b['usage'],
                 exit_code=b['exit_code'],output_local=count(b['text']),tool_count=b['tool_count'],
                 elapsed_ns=b['elapsed_ns'],five_tag=parse(b['text'])['compliant'],
                 truncated=b['truncated'],valid=b['ok'],lean_record=rd(p,a,r).name if b['ok'] else None))
            if b['throttle']:
                self.slow.set()
                if not SLOW.exists():put(SLOW,dict(since=attempt))
            if b['ok']:return b
            if not b['retryable'] or j==3:
                self.halt.set()
                raise RuntimeError('failed attempt '+attempt)
            if not (CALLS/(name+f'-{j+1}')).exists():
                if self.halt.wait(20*2**j):raise RuntimeError('dispatch stopped')
    def round(self,w,p,a,r,priv,old,board,origin):
        path=rd(p,a,r)
        if path.exists():
            x=read(path)
            require(x['origin']==origin and len(x['events'])==4,'invalid checkpoint')
            for i,e in enumerate(x['events'],1):
                req=prompt_for(p,a,r,i,priv,old,board)
                d=CALLS/e['attempt'];b=replay(d)
                require(b['ok'] and b['request_sha']==e['req_sha'] and
                        read(d/'request.json')['identity']['prompt']==req[0],'request drift')
            return x
        require(not self.pause.is_set(),'paused at round boundary; rerun to resume')
        start=time.time()
        reqs=[prompt_for(p,a,r,i,priv,old,board) for i in SEATS]
        with cf.ThreadPoolExecutor(4) as pool:
            jobs=[pool.submit(self.seat,p,a,r,i,reqs[i-1]) for i in SEATS]
            receipts=[f.result() for f in jobs]
        returned=time.time()
        items=[process(w,p,a,r,i,reqs[i-1],receipts[i-1],priv,board) for i in SEATS]
        b=barrier(items,origin)
        put(DATA/'timing'/path.name,dict(start=start,returned=returned,end=time.time()))
        pin(path,b)
        print(p,a,r,'OK seats',sum(x[0]['verified'] for x in items),flush=True)
        return b
    def question(self,p,plan):
        w=self.pool.get()
        try:
            for a in (plan['allocation'][p]['order'] if plan else ['prefix']):
                priv,old,origin=initial(p,a,plan);board=[];history=[]
                for r in ([1,2] if a=='prefix' else [3,4,5]):
                    require(not self.halt.is_set(),'dispatch stopped')
                    with self.lane if self.slow.is_set() else nullcontext():
                        x=self.round(w,p,a,r,priv,old,board,origin)
                    history.append(x);priv=x['priv'];board=x['board']
                if a=='prefix':pin(fr(p),freeze(p,priv,board,history))
        except BaseException:
            self.halt.set();raise
        finally:self.pool.put(w)
    def batch(self,questions,plan):
        pending=list(questions)
        while pending:
            n=1 if self.slow.is_set() else 2
            with cf.ThreadPoolExecutor(n) as pool:
                futures=[pool.submit(self.question,p,plan) for p in pending[:n]]
                for f in futures:f.result()
            pending=pending[n:]
    def stage(self,questions,plan=None):
        label='B' if plan else 'A'
        for j in range(0,len(questions),4):
            part=questions[j:j+4]
            self.batch(part,plan)
            heartbeat(f'{label}-{j+len(part):02}')
            progress()
def dry_run():
    for d in DOM:
        for i in range(4):
            require(sorted(q['assignment']['roles'][i] for q in QS.values() if q['domain']==d)==list(SEATS),'Latin roles')
    for n in range(17):
        alloc=allocation(list(QS)[:n])
        for rec in alloc.values():
            require(sorted(rec['order'])==sorted(ARMS) and resets('off2',rec)==resets('on2',rec),'rotation')
        pairs=Counter(tuple(x['half']) for x in alloc.values())
        nums=[pairs[t] for t in itertools.combinations(SEATS,2)]
        require(max(nums)-min(nums)<=1,'pair balance')
        seats=[sum(v for pair,v in pairs.items() if i in pair) for i in SEATS]
        require(max(seats)-min(seats)<=1,'seat balance')
    for p in QS:
        for i in SEATS:
            prompt_for(p,'prefix',1,i,[blank() for _ in SEATS],[],[])
    print('DRY PASS: probe=16; domains=4x4; Latin roles; prefix=128; suffix=72 x unsolved (0..16); masks balanced; unit='+UNIT+'; live calls=0')
def experiment(runner):
    runner.stage(list(QS))
    plan=select();pin(PLAN,plan)
    if plan['unsolved']:runner.stage(plan['unsolved'],plan)
    # Last batch heartbeat is also the end-of-stage/end-of-run sample.
    pin(END,dict(end=time.time(),unsolved=plan['unsolved']))

def run():
    if END.exists():return
    require(not STOP.exists(),'quota stop')
    require(read(SM)['passed'] and replay(CALLS/'smoke')['ok'],'run smoke first')
    guard(read(BASE),read(BASE))
    pin(DATA/'config.json',seal_config())
    if STAGE.exists():
        heartbeat('resume-'+str(time.time_ns()))
    else:
        if time.time()-datetime.datetime.fromisoformat(read(BASE)['timestamp'].replace('Z','+00:00')).timestamp()>300:
            heartbeat('preflight')
        put(STAGE,dict(start=time.time(),lean=check_version()))
    runner=Runner()
    def pause(*_):
        runner.pause.set()
        print('Pause requested. Finishing in-flight rounds.',flush=True)
    previous=signal.signal(signal.SIGINT,pause)
    try:
        for _ in range(1 if runner.slow.is_set() else 2):
            w=Worker();w.start();runner.pool.put(w)
        experiment(runner)
    finally:
        signal.signal(signal.SIGINT,previous)
        while not runner.pool.empty():runner.pool.get().close()
        progress()
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dry-run',action='store_true')
    if parser.parse_args().dry_run:dry_run();return
    with exclusive():
        try:run()
        except Exception:
            if not STOP.exists():raise
        from audit_and_report import audit
        audit()
        if STOP.exists():sys.exit(2)
if __name__=='__main__':main()
