import sys
sys.dont_write_bytecode=True
from rounds import *
from verifier import Worker,ENV,seal
import subprocess
PROGRESS=ROOT/'PROGRESS.md'
STAGGER=.45

SMALL=seal(dict(binders='(n : ℕ)',goal='n = n',args=['n'],opens=''))
SMOKE=BAN+'Synthetic Lean 4.33.1 smoke check. Reply exactly with these five fields, one marker per line, for '+declaration(SMALL)+'\nTIP\nUse reflexivity.\nNOTE\nDirect.\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\nrfl'

def preflight():
    check=read(AUDIT/'stage0.json')
    require(check['version']==subprocess.check_output([str(ENV/'runlean'),'--version'],text=True).strip() and 'version 4.33.1' in check['version'],'Lean version')
    require(check['worker_sha']==fhash(ENV/'WorkerExact.lean') and check['runlean_sha']==fhash(ENV/'runlean'),'Lean environment drift')
    require(not list(WORK.iterdir()),'nonempty working directory')
    files='core blind design protocol verifier transport rounds run_phase1_probe'.split()
    return dict(scripts={name:fhash(ROOT/(name+'.py')) for name in files},probe=fhash(AUDIT/'probe_lock.json'),lean=fhash(AUDIT/'stage0.json'),model=MODEL,arms=list(ARMS))

def smoke_ok(result,worker):
    parts=parse(result['text'])
    require(result['ok'] and result['usage_complete'] and result['tool_count']==0 and parts['compliant'] and not parts['fact'] and not parts['justify'] and worker.verify(SMALL,parts['proof'])['ok'],'smoke gate failed')

def dry_run():
    preflight()
    chosen=balanced(list(QS));plan=allocation(chosen);total=0
    for ident in QS:
        private,old,_=initial(ident,'prefix',None);board=[]
        for turn in (1,2):
            for seat in SEATS:prompt_for(ident,'prefix',turn,seat,private,old,board);total+=1
            board=[new_card(seat,'test',None,None) for seat in SEATS]
        if ident not in chosen:continue
        for arm in plan[ident]['order']:
            for turn in (3,4,5):
                for seat in SEATS:
                    request=prompt_for(ident,arm,turn,seat,private,board,board if turn>=4 else [])
                    require(len(request[1]['new_peers'])==(3 if arm.startswith('on') and turn>=4 else 0),'communication mask')
                    total+=1
    require(total==880 and '--ephemeral' in argv(False) and '--ephemeral' not in argv(True),'plan size')
    print('OFFLINE: 20 probes; A 160 seats; B 0..720 seats; 16 in flight; 4 Lean workers; 0 model calls')

class Gate:
    def __init__(self):
        self.lock=threading.Condition();self.active=0;self.cap=16;self.next_start=0
        self.questions=collections.Counter()
        self.halt=threading.Event()

    def take(self,question):
        with self.lock:
            while not self.halt.is_set():
                delay=self.next_start-time.monotonic()
                allowed=question in self.questions or len(self.questions)<self.cap//4
                if allowed and self.active<self.cap and delay<=0:
                    self.questions[question]+=1
                    self.active+=1;self.next_start=time.monotonic()+STAGGER
                    return
                self.lock.wait(timeout=delay if delay>0 else None)
            raise RuntimeError('dispatch paused')

    def release(self,question,throttle,attempt):
        with self.lock:
            self.questions[question]-=1
            if not self.questions[question]:del self.questions[question]
            self.active-=1
            if throttle:
                self.cap=8
                self.next_start=max(self.next_start,time.monotonic()+15*2**attempt)
            self.lock.notify_all()

    def send(self,label,text,meta):
        for attempt in range(4):
            name=f'{label}-a{attempt}'
            if (CALLS/name/'receipt.json').exists():
                receipt=execute(name,text,meta)
                if receipt['throttle']:self.cap=8
            else:
                self.take(meta['question']);slow=False
                try:
                    receipt=execute(name,text,meta);slow=receipt['throttle']
                    if not receipt['ok'] and (not receipt['retryable'] or attempt==3):self.halt.set()
                except BaseException:
                    self.halt.set();raise
                finally:self.release(meta['question'],slow,attempt)
            if receipt['ok']:return receipt
            require(receipt['retryable'],'invalid call: '+name)
        raise RuntimeError('retry budget exhausted: '+label)

class LeanPool:
    def __init__(self):
        self.local=threading.local();self.workers=[]
        self.pool=cf.ThreadPoolExecutor(4)
    def __enter__(self):return self
    def __exit__(self,*args):
        self.pool.shutdown()
        for worker in self.workers:worker.close()
    def run(self,task,args):
        if not hasattr(self.local,'worker'):
            self.local.worker=Worker();self.workers.append(self.local.worker)
        return task(self.local.worker,*args)
    def submit(self,task,*args):return self.pool.submit(self.run,task,args)

def duration(start,end):
    return (datetime.datetime.fromisoformat(end)-datetime.datetime.fromisoformat(start)).total_seconds()

def checkpoints(plan):
    for offset in range(0,20,4):yield f'A{offset+4:02}',list(QS)[offset:offset+4]
    if plan:
        chosen=plan['selected']
        for offset in range(0,len(chosen),2):
            pair=chosen[offset:offset+2];yield f'B{offset+len(pair):02}',pair

class Runner:
    def __init__(self,lean,seats):
        self.lean=lean;self.seats=seats;self.gate=Gate();self.lock=threading.Lock()
        self.events={};self.sample=None;self.plan=None
        for path in ROUNDS.glob('*.json'):self.events[path.name]=read(path)['events']

    def progress(self,status):
        with self.lock:
            events=[event for batch in self.events.values() for event in batch]
            done={event['question'] for event in events if event['round']==2}
            solved={event['question'] for event in events if event['arm']=='prefix' and event['verified']} & done
            tokens=sum(event['usage']['total_tokens'] for event in events)
            elapsed=duration(read(CALLS/'baseline/request.json')['started'],now()) if BASE.exists() else 0
            output=['# 阶段 1 · '+status,now(),f'前缀完成 {len(done)}/20，解出 {len(solved)}，未解 {len(done-solved)}。',f'已封存 {len(events)} 席，成功返回席累计 {tokens:,} tokens，含暂停 {60*len(events)/max(elapsed,1):.2f} 席/分钟。']
            if BASE.exists():
                baseline=read(BASE);latest=read(STOP)['sample'] if STOP.exists() else self.sample or baseline
                output.append(f"周用量 {baseline['used_percent']}% → {latest['used_percent']}%（最近心跳 {latest['timestamp']}）。")
            for source in sorted({row['source'] for row in metadata().values()}):
                ids={ident for ident in QS if metadata()[ident]['source']==source}
                output.append(f'{source}：完成 {len(ids&done)}/{len(ids)}，解出 {len(ids&solved)}，未解 {len(ids&(done-solved))}。')
            for arm in ARMS:
                batch=[event for event in events if event['arm']==arm]
                output.append(f"{arm}：{len(batch)}/{12*len(self.plan['selected']) if self.plan else '待定'} 席；已解 {len({event['question'] for event in batch if event['verified']})} 题。")
            write(PROGRESS,'\n\n'.join(output)+'\n')

    def lane(self,ident,arm):
        priv,old,origin=initial(ident,arm,self.plan);history=[];board=[]
        for turn in ((1,2) if arm=='prefix' else (3,4,5)):
            requests=[prompt_for(ident,arm,turn,seat,priv,old,board) for seat in SEATS]
            calls={self.seats.submit(self.gate.send,key(ident,arm,turn,seat),*req[:2]):(seat,req) for seat,req in zip(SEATS,requests)}
            proofs={}
            for future in cf.as_completed(calls):
                seat,req=calls[future]
                proofs[seat]=self.lean.submit(process,ident,arm,turn,seat,req,future.result(),priv,board)
            state=barrier([proofs[seat].result() for seat in SEATS],origin)
            path=rd(ident,arm,turn);pin(path,state);history.append(state)
            priv,board=state['priv'],state['board']
            with self.lock:self.events[path.name]=state['events']
            self.progress(ident+' '+arm+' R'+str(turn))
        if arm=='prefix':pin(fr(ident),freeze(ident,priv,board,history))

    def wave(self,label,lanes):
        with cf.ThreadPoolExecutor(12) as pool:
            while lanes:
                width=2 if self.gate.cap==8 and label.startswith('A') else 12
                futures=[pool.submit(self.lane,*lane) for lane in lanes[:width]];lanes=lanes[width:]
                try:
                    for future in cf.as_completed(futures):future.result()
                except BaseException:
                    self.gate.halt.set();raise
        sample=heartbeat(label)
        if sample['timestamp']>=self.sample['timestamp']:self.sample=sample
        self.progress(label+' 心跳通过')

    def run(self):
        require(not STOP.exists(),'quota stop locked')
        pin(STAGE,preflight())
        resumed=BASE.exists()
        self.sample=heartbeat('baseline')
        if resumed and not (DATA/'complete.json').exists():
            self.sample=heartbeat('resume'+str(len(list((DATA/'quota').glob('resume*.json')))))
        result=execute('smoke',SMOKE,dict(kind='smoke'))
        self.lean.submit(lambda worker:smoke_ok(result,worker)).result()
        self.progress('冒烟通过')
        for label,ids in checkpoints(None):self.wave(label,[(ident,'prefix') for ident in ids])
        self.plan=select();pin(PLAN,self.plan)
        for label,ids in checkpoints(self.plan):
            if label.startswith('B'):
                self.wave(label,[(ident,arm) for ident in ids for arm in self.plan['allocation'][ident]['order']])
        pin(DATA/'complete.json',dict(plan=sha(self.plan),last=self.sample))
        self.progress('完成，待独立审计')

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--dry-run',action='store_true')
    if parser.parse_args().dry_run:return dry_run()
    with exclusive(),LeanPool() as lean,cf.ThreadPoolExecutor(16) as seats:
        runner=Runner(lean,seats)
        for sig in (signal.SIGINT,signal.SIGTERM):signal.signal(sig,lambda *_:runner.gate.halt.set())
        try:runner.run()
        except BaseException:
            if STOP.exists():
                runner.progress('额度停发');print('额度停发，运行 python3 -B audit_phase1.py 审计已记录数据。')
                raise SystemExit(2)
            runner.progress('暂停，检查回执');raise

if __name__=='__main__':main()
