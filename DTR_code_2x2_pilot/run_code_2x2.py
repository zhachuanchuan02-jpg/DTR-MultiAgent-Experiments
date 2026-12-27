from common import *
from transport import MODEL,turn
from quota import enforce,meter,WINDOW
import argparse,ast,difflib,hashlib,re,threading,fcntl
from concurrent.futures import ThreadPoolExecutor

ARMS={'C_fact_off':(0,0),'C_tip_only':(0,1),'C_fact_only':(1,0),'C_both':(1,1)}
RUN=Path('run')
STOP=threading.Event()
LOCK=threading.Lock()
def digest(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True).encode()).hexdigest()

def pool_digest(tasks):
    # Re-screening updates wall times, which are not part of task identity.
    items=[]
    for t in tasks:
        item={k:v for k,v in t.items() if k!='runs'}
        item['base_sha256']=hashlib.sha256(Path('bases',t['id']+'.zip').read_bytes()).hexdigest()
        items.append(item)
    return digest(items)

def clean_tip(s):
    if (isinstance(s,str) and re.fullmatch(r'[一-鿿，。！？、]{6,240}',s)
        and not re.search('报错|断言|堆栈|测试输出|补丁|脚本|用例',s)):return s
    return ''

def handoff(arm,senior):
    f,t=ARMS[arm]; data={}
    if t:data['TIP']=clean_tip(senior.get('tip',''))
    if f:data['FACT']={k:senior['facts'][k] for k in ('diff','pytest','mre','mre_output') if k in senior['facts']}
    return data

def prompt(t,arm,senior,files):
    text="""Fix this Python bug. Return ONE JSON object per turn, no markdown.
Actions: {"action":"read","path":"...","start":1,"lines":160}, {"action":"search","text":"literal"},
{"action":"edit","path":"...","old":"unique exact substring","new":"replacement"},
{"action":"test","patch":"optional incremental unified diff"}, {"action":"submit","patch":"optional unified diff against current edits, or empty string"}. Edit only existing package .py files. Submit freezes edits immediately.
6000 total output tokens, 180 seconds, 8 pytest invocations including final verification. No commentary in code.
"""
    if arm=='senior':
        text+='On submit include tip (one Chinese natural-language hypothesis, Chinese characters and Chinese punctuation only, no evidence or code) and optional mre (minimal Python pytest source with test_bug asserting expected behavior, no comments).\n'
    else:
        text+=json.dumps(handoff(arm,senior),ensure_ascii=False)+'\n'
    return text+json.dumps(dict(bug=re.sub(r'\s*\(#\d+\)$','',t['title']),files=files,visible=t['visible']),ensure_ascii=False)

def ask(messages,left,deadline,start):
    guard(16_000_000)
    with LOCK:
        if STOP.is_set() or (RUN/'halt').exists():raise RuntimeError('halt')
        try:enforce(start,meter())
        except Exception:
            STOP.set();(RUN/'halt').touch();raise
    if time.monotonic()>=deadline:raise TimeoutError
    if (RUN/'halt').exists():raise RuntimeError('quota halt')
    return turn(messages,left,deadline)

def diff_of(initial,w):
    return ''.join(''.join(difflib.unified_diff(old.splitlines(True),(w/p).read_text().splitlines(True),'a/'+p,'b/'+p))
                   for p,old in initial.items() if editable(p))

def seat(t,arm,senior,start):
    deadline=time.monotonic()+min(180,start+WINDOW-time.time())
    left=6000;calls=0
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        w=Path(tmp);unpack(t,w)
        initial={str(p.relative_to(w)):p.read_text() for p in sorted(w.rglob('*.py')) if not p.is_symlink()}
        msgs=[dict(role='user',content=prompt(t,arm,senior,list(initial)))]
        def test(work,args):
            nonlocal calls
            if calls>=8 or time.monotonic()>=deadline:raise TimeoutError
            calls+=1
            # Discard all writes from candidate code before another action.
            import shutil
            with tempfile.TemporaryDirectory(dir=ROOT) as clean:
                shutil.copytree(work,clean,dirs_exist_ok=True)
                r=pytest(Path(clean),args,min(5,deadline-time.monotonic()),secure=True)
            guard(8_000_000)
            if r['rc']==-6 or 'sandbox_apply:' in r['out'] or 'sandbox-exec:' in r['out']:raise RuntimeError('isolation failed')
            return r
        while left>=16 and time.monotonic()<deadline:
            a,n=ask(msgs,left,deadline,start);left-=n
            if time.monotonic()>=deadline or STOP.is_set():raise TimeoutError
            op=a.get('action',a.get('op'));p=a.get('path','');answer='invalid action'
            if left<0:
                return dict(diff='',facts={},tip='',tokens=6000-left,pytest=calls,submitted=False,over_budget=True)
            if op in ('test','submit') and a.get('patch'):
                try:candidate_patch(w,a['patch'])
                except (sp.CalledProcessError,ValueError):
                    if op=='submit':
                        return dict(diff='',facts={},tip='',tokens=6000-left,pytest=calls,submitted=True,invalid=True)
                    op=None
            if op=='submit':
                patch=diff_of(initial,w)
                facts={}
                if arm=='senior':
                    r=test(w,t['visible'])
                    facts['pytest']=r['out']
                    if patch and passed(r)>=t['old_passed']>0:facts['diff']=patch
                    mre=a.get('mre','')
                    if isinstance(mre,str) and mre and len(mre)<3000 and calls<=6 and time.monotonic()+11<deadline:
                        try:
                            tree=ast.parse(mre)
                            if not any(isinstance(x,ast.Assert) for x in ast.walk(tree)):raise ValueError
                            mre=ast.unparse(tree)
                            with tempfile.TemporaryDirectory(dir=ROOT) as tmp2:
                                base=Path(tmp2);unpack(t,base)
                                (base/'test_mre.py').write_text(mre)
                                results=[test(base,['test_mre.py::test_bug','--tb=no']) for _ in range(2)]
                                if (all(x['rc']==1 and 'FAILED test_mre.py::test_bug' in x['out'] for x in results)
                                    and len({re.sub(r'in [0-9.]+s','',x['out']) for x in results})==1):
                                    facts.update(mre=mre,mre_output=results[0]['out'])
                        except (ValueError,SyntaxError):pass
                return dict(diff=patch,facts=facts,tip=clean_tip(a.get('tip','')) if arm=='senior' else '',tokens=6000-left,pytest=calls,submitted=True)
            if op=='read' and p in initial:
                i=max(0,int(a.get('start',1))-1)
                answer=''.join((w/p).read_text().splitlines(True)[i:i+min(220,int(a.get('lines',160)))])
            elif op=='search' and a.get('text'):
                answer='\n'.join(f'{f}:{i}: {l}' for f in initial for i,l in enumerate((w/f).read_text().splitlines(),1) if a['text'] in l)
            elif op=='edit' and p in initial and editable(p) and a.get('old'):
                s=(w/p).read_text()
                if s.count(a['old'])==1:
                    new=s.replace(a['old'],a['new'])
                    guard(len(new.encode())+8192)
                    (w/p).write_text(new.rstrip('\n')+'\n');answer='edited'
                else:answer='old must match exactly once'
            elif op=='test' and calls<8-(arm=='senior'):answer=test(w,t['visible'])['out']
            msgs.extend([dict(role='assistant',content=json.dumps(a)),dict(role='user',content=answer[:12000])])
        return dict(diff='',facts={},tip='',tokens=6000-left,pytest=calls,submitted=False)

def worker(payload):
    t,arm,senior,start=payload
    def expired(*args):raise TimeoutError
    signal.signal(signal.SIGALRM,expired)
    signal.setitimer(signal.ITIMER_REAL,180)
    try:return seat(t,arm,senior,start)
    except TimeoutError:return dict(diff='',facts={},tip='',submitted=False,timeout=True)
    finally:signal.setitimer(signal.ITIMER_REAL,0)

def record(t,arm,senior,start):
    path=RUN/t['id']/(arm+'.json')
    source=digest(senior)
    if path.exists():
        row=load(path)
        if row['source']!=source:raise RuntimeError('unpaired seat')
        return row
    if STOP.is_set():raise RuntimeError('stopped')
    guard(16_000_000)
    enforce(start,0)
    if (RUN/'halt').exists():raise RuntimeError('halt')
    import sys
    child=sp.run([sys.executable,'-B','-c','from run_code_2x2 import *; import sys; print(json.dumps(worker(json.load(sys.stdin))))'],
        input=json.dumps([t,arm,senior,start]),text=True,stdout=sp.PIPE,timeout=min(182,start+WINDOW-time.time()),check=True)
    row=json.loads(child.stdout);row.update(source=source)
    save(path,row)
    return row

def batch(tasks,start):
    snapshot={}
    for t in tasks:
        senior=record(t,'senior',None,start)
        with ThreadPoolExecutor(2) as pool:
            rows=list(pool.map(lambda arm:record(t,arm,senior,start),ARMS))
        snapshot[t['id']]={'senior':senior,**dict(zip(ARMS,rows))}
    save(RUN/'frozen.json',dict(rows=snapshot,sha256=digest(snapshot),pool=pool_digest(tasks)))

def main():
    guard()
    parser=argparse.ArgumentParser()
    parser.add_argument('--live',action='store_true');parser.add_argument('--resume',action='store_true')
    parser.add_argument('--limit',type=int)
    a=parser.parse_args()
    tasks=load('pool24.json')
    if a.limit is not None and not 1<=a.limit<=len(tasks):parser.error('invalid limit')
    if not a.live:
        print('dry-run',len(tasks[:a.limit]),'tasks, 1 senior +',list(ARMS),'concurrency 2, no requests')
        return
    RUN.mkdir(exist_ok=True)
    lock=open(RUN/'lock','a')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    state=RUN/'plan.json'
    if (RUN/'frozen.json').exists():raise RuntimeError('already frozen')
    if state.exists()!=a.resume:raise RuntimeError('check --resume and plan')
    if a.resume and a.limit is None:a.limit=load(state)['count']
    tasks=tasks[:a.limit]
    plan=dict(count=len(tasks),pool=pool_digest(tasks),model=MODEL,transport='codex-exec',effort='low')
    if a.resume:
        old=load(state);start=old.pop('start')
        if old!=plan:raise RuntimeError('plan drift')
        enforce(start,0)
    else:start=time.time()
    enforce(start,meter())
    for t in tasks:
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            w=Path(tmp);unpack(t,w)
            r=pytest(w,t['visible'],secure=True)
            if passed(r)<t['old_passed']:raise RuntimeError((t['id'],'isolated baseline failed',r))
    if (RUN/'halt').exists():(RUN/'halt').unlink()
    save(state,dict(plan,start=start))
    batch(tasks,start)
if __name__=='__main__':main()
