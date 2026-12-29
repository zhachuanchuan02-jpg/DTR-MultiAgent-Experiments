import copy, sys, threading, shutil, queue, argparse
from pathlib import Path
sys.path.insert(0,'/Users/chen/cc随手做/DTR_v7_fact_only_astra_low_mathlib100')
import pilot as p, verifier as v, transport as tr, budget, report
from core import *
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
T='T7_keep1_tip_only'
A=(*p.ARMS,T)
out=p.out
original=p.state
def state(a,r,i,prev,snap,r2):
    me,cards,prior=original(p.KEEP if a==T else a,r,i,prev,snap,r2)
    if a==T and r>=4 and i!=1:
        cards=[dict(c,facts={}) if c['seat']==1 else c for c in cards
               if c['seat']!=1 or c['tip'].strip()]
    return me,cards,prior
p.state=state
p.RETAIN=(*p.RETAIN,T)

def cohort():
    plan=read(out/'plan.json')
    for k,h in plan['code'].items():
        require(fhash((ROOT if (ROOT/k).exists() else ROOT/'lean_env')/k)==h,k)
    require(plan['params']==tr.PARAM and list(p.ARMS)==plan['arms'],'plan drift')
    pool={q['id']:q for q in plan['pool']}
    ids=read(out/'cohort.json')
    require(len(ids)==len(set(ids))==100,'cohort')
    return [(pool[k],read(out/k/'prefix/snapshot.json')) for k in ids]

def latest(base):
    best=None
    for f in sorted(base.glob('*/*/*/*.jsonl'),key=lambda x:x.stat().st_mtime,reverse=True):
        if best and f.stat().st_mtime<best[0]-2:break
        with f.open('rb') as stream:
            for line in stream:
                if b'"rate_limits"' not in line or b'"token_count"' not in line:continue
                try:
                    e=json.loads(line)
                    if e['payload']['type']!='token_count':continue
                    t=datetime.datetime.fromisoformat(e['timestamp'].replace('Z','+00:00')).timestamp()
                    u=float(e['payload']['rate_limits']['primary']['used_percent'])
                    if 0<=u<=100:best=max(best or (t,u),(t,u))
                except (KeyError,TypeError,ValueError):continue
    if not best or time.time()-best[0]>1800:raise Pause('missing or stale quota')
    return best[1]

class Pause(RuntimeError):pass
class Guard:
    def __init__(self,limit):
        self.limit=limit
        self.lock=threading.Lock()
        self.last=0
        self.used=None
    def reserve(self):
        with self.lock:
            if tr.STOP.is_set():raise Pause('halted')
            if self.used is None or time.monotonic()-self.last>1:
                u=latest(Path.home()/'.codex/sessions')
                if u!=self.used:print(now(),'primary used',u)
                self.used=u
                self.last=time.monotonic()
            if self.used>=self.limit:raise Pause('quota threshold')
parse=tr.parse_response
def checked(proc):
    diagnostics=proc.stderr+'\n'+'\n'.join(l for l in proc.stdout.splitlines() if re.search(r'"type":\s*"(error|turn.failed)"',l))
    if re.search(r'\b(?:usage[ _-]limit(?:[ _-](?:reached|exceeded))?|quota[ _-]exceeded)\b',diagnostics,re.I):
        raise Pause('quota exceeded')
    # Give transport's transient matcher a known spelling without changing the original.
    if re.search(r'\btoo many requests\b|\brate[_-]?limit(?:ed|[_-]\w+)?\b',diagnostics,re.I):
        proc=copy.copy(proc)
        proc.stderr+='\nrate limit'
    return parse(proc)
def call(path,text):
    cached=path.exists()
    obj=tr.call(path,text)
    if not cached:print(now(),'Astra reply',path.parents[1].name,path.stem)
    return obj

class Pool(v.LeanPool):
    def __init__(self):
        self.count=3
        self.pool=ThreadPoolExecutor(self.count)
        self.available=queue.Queue()
        self.workers=[]

def flip(values):
    dist=Counter({0:1})
    for n in values:
        nxt=Counter()
        for k,w in dist.items():
            nxt[k+n]+=w
            nxt[k-n]+=w
        dist=nxt
    return sum(w for k,w in dist.items() if abs(k)>=abs(sum(values)))/(1<<len(values))

def render(rows):
    lines=['# DTR v7 · 100 paired problems','',
        'Any verified solution in rounds 3–5 counts as a win. New covers seats 2–4. Direct counts sum distinct Seat 1 semantic references per accepted lemma or full proof.','',
        '|Arm|Wins / 100|Seat 1|New|New only|1 → New lemma|1 → New full|','|---|---:|---:|---:|---:|---:|---:|']
    for a in A:
        m=sum((x[a] for _,x in rows),Counter())
        if a==T:require(not (m['lemma 1>N'] or m['full 1>N']),'T7 direct dependency')
        lines.append('|'+a+'|'+'|'.join(str(m[k]) for k in ('win','old','new','only','lemma 1>N','full 1>N'))+'|')
    cells=[p.OFF,p.FACT_ONLY,T,p.KEEP]
    for key,title in [('win','Any seat'),('new','New seats')]:
        data=[[x[a][key] for a in cells] for _,x in rows]
        a,b,c,d=map(sum,zip(*data))
        lines.extend(['',f'## {title} · wins / 100','','|FACT|TIP off|TIP on|','|---|---:|---:|',f'|Off|{a}|{c}|',f'|On|{b}|{d}|','',
            'Main effects average both strata. Interaction is the difference in FACT effects with TIP on versus off. Exact two-sided problem-level sign flips assume sign symmetry. All p-values are unadjusted.','',
            '|Contrast|Percentage points|Exact p|','|---|---:|---:|'])
        for label,scale,vals in [('FACT',2,[b+d-a-c for a,b,c,d in data]),('TIP',2,[c+d-a-b for a,b,c,d in data]),('FACT × TIP',1,[d-b-c+a for a,b,c,d in data])]:
            lines.append(f'|{label}|{sum(vals)/scale:+.1f}|{flip(vals):.8g}|')
        lines.extend(['','|Switch on|Domain|Gains|Losses|Exact two-sided McNemar p|','|---|---|---:|---:|---:|'])
        for name,i,j in [('FACT (TIP off)',0,1),('FACT (TIP on)',2,3),('TIP (FACT off)',0,2),('TIP (FACT on)',1,3)]:
            for dom in ('All',*report.DOM):
                z=Counter(y[j]-y[i] for (region,_),y in zip(rows,data) if dom in ('All',region))
                lines.append(f'|{name}|{dom}|{z[1]}|{z[-1]}|{report.exact(z[1],z[-1]):.8g}|')
    return '\n'.join(lines)+'\n'

def metrics(q,s,a):
    events=[]
    parent=s
    for r in (3,4,5):
        obj=p.check_sha(read(out/q['id']/a/f'r{r}.json'),a)
        require(obj['parent']==sha(parent) and len(obj['items'])==4,'invalid round')
        parent=obj['items']
        for e,_,_ in parent:
            reply=read(out/q['id']/a/('r%ds%d.reply'%(r,e['seat'])))
            require(sha(reply['content'])==e['reply_sha'],'reply drift')
            events.append(dict(e,tokens=reply['usage']['total_tokens']))
    return report.metrics(events)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--resume',action='store_true')
    parser.add_argument('--max-used-pct',type=float,default=96)
    opt=parser.parse_args()
    require(0<opt.max_used_pct<=100,'threshold')
    with p.exclusive(),(ROOT.parent/'.dtr_astra_low_mathlib100.lock').open('a') as lock,tempfile.TemporaryDirectory() as tmp:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        qs=cohort()
        todo=[]
        for q,s in qs:
            path=out/q['id']/T
            require(opt.resume or not path.exists(),'use --resume')
            if (path/'r5.json').exists():
                require(all((path/f'r{r}.json').exists() for r in (3,4)),'gap')
                p.run(q,T,s)
            else:todo.append((q,s))
        print(now(),'PID',os.getpid(),'remaining',len(todo))
        if todo:
            budget.active=Guard(opt.max_used_pct)
            budget.reserve()
            tr.CMD.remove('--ephemeral')
            tr.parse_response=checked
            p.call=call
            v.ENV=Path(tmp)
            for k in ('home','tmp'):(v.ENV/k).mkdir()
            for k in ('WorkerExact.lean','runlean'):shutil.copy2(ROOT/'lean_env'/k,v.ENV/k)
            (v.ENV/'mathlib').symlink_to(ROOT.parent/'.dtr_lean4331')
            print(v.lean_version())
            def job(pair):
                if tr.STOP.is_set():return
                try:p.run(pair[0],T,pair[1])
                except BaseException:
                    tr.STOP.set()
                    raise
            with Pool() as p.lean,ThreadPoolExecutor(p.WIDTH*4) as p.net,ThreadPoolExecutor(p.WIDTH) as jobs:
                print('Lean PIDs',*[w.proc.pid for w in p.lean.workers])
                try:list(jobs.map(job,todo))
                except RuntimeError:
                    if 'Pause:' in tr.STOP_REASON:raise Pause(tr.STOP_REASON)
                    raise
        rows=[(q['domain'],{a:metrics(q,s,a) for a in A}) for q,s in qs]
        write(out/'report_2x2.md',render(rows))
        print(now(),'complete',len(rows))
if __name__=='__main__':
    try:main()
    except Pause as exc:print(now(),'PAUSED',exc)
