import sys,os,fcntl
sys.dont_write_bytecode=True
sys.path.insert(0,'/Users/chen/cc随手做/DTR_v7_fact_only_ds100_gold')
import pilot as p, report, budget
from core import read,require,write,canonical,sha,fhash
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
T='T7_keep1_tip_only'
Z,B,F,O=p.ARMS
arms=(Z,B,F,T,O)
out=p.out
original=p.state
def state(a,r,i,prev,snap,r2):
    if a!=T:return original(a,r,i,prev,snap,r2)
    me,cards,prior=original(B,r,i,prev,snap,r2)
    if r>=4 and i!=1:
        cards=[dict(seat=1,tip=c['tip'],facts={}) if c['seat']==1 else c
               for c in cards if c['seat']!=1 or c['tip']]
    return me,cards,prior
p.state=state
p.RETAIN+=(T,)

def cohort():
    plan=read(out/'plan.json')
    ids=read(out/'cohort.json')
    require(len(set(ids))==len(ids)==plan['n']==100 and tuple(plan['arms'])==p.ARMS and plan['params']==p.PARAM,'plan')
    for name,h in plan['code'].items():
        base=p.ROOT/'lean_env' if name in ('WorkerExact.lean','runlean') else p.ROOT
        require(fhash(base/name)==h,name)
    pool={q['id']:q for q in plan['pool']}
    rows=[]
    for k in ids:
        d=out/k
        require(d.resolve().parent==out and (d/T).resolve()==d/T,'path')
        s=read(d/'prefix/snapshot.json')
        p.history(d,s)
        require(not s['solved'],'prefix solved')
        rows.append((pool[k],s))
    return rows

def score(q,s,a):
    d=out/q['id']/a
    parent=s
    events=[]
    for r in (3,4,5):
        obj=p.check_sha(read(d/f'r{r}.json'),a)
        require(obj['parent']==sha(parent),'parent')
        parent=obj['items']
        require(tuple(e['seat'] for e,_,_ in parent)==p.SEATS,'seats')
        for e,_,_ in parent:
            x=read(d/("r%ds%d.reply"%(r,e['seat'])))
            require(e['round']==r and e['req_sha']==x['request_sha'] and e['reply_sha']==sha(x['content']),'receipt')
            events.append(dict(e,tokens=x['usage']['total_tokens']))
    return report.metrics(events)

def flip(values):
    counts=Counter({0:1})
    for v in values:
        nxt=Counter()
        for k,n in counts.items():
            nxt[k+v]+=n
            nxt[k-v]+=n
        counts=nxt
    return sum(n for k,n in counts.items() if abs(k)>=abs(sum(values)))/2**len(values)

def render(data):
    sums={a:sum(data[a],Counter()) for a in arms}
    lines=['# DS100 后缀实验','', '|臂|胜题|成功率|席1|新人并集|仅新人|仅新人晚胜|后缀 tokens|','|---|---:|---:|---:|---:|---:|---:|---:|']
    for a,m in sums.items():
        lines.append(f"|{a}|{m['win']}|{m['win']}%|{m['old']}|{m['new']}|{m['only']}|{m['late']}|{m['tokens']}|")
    lines+=['','仅新人晚胜指席1未胜且首次胜出在 r4–5。每臂 100 题，每题 12 席次。','','## FACT × TIP','',
            '|席1向新人发送|−TIP|+TIP|','|---|---|---|',
            *[f"|{label}|{a} {sums[a]['win']}%|{b} {sums[b]['win']}%|" for label,a,b in [("−FACT",O,T),("+FACT",F,B)]],
            '','按同一题的胜负指标计算，记 O、F、T、B 分别为关闭、仅 FACT、仅 TIP、全开。','']
    rows=[tuple(x['win'] for x in row) for row in zip(*(data[a] for a in (O,F,T,B)))]
    for label,formula,scale,values in [
        ('FACT 主效应','(F+B−O−T)/2',2,[f+b-o-t for o,f,t,b in rows]),
        ('TIP 主效应','(T+B−O−F)/2',2,[t+b-o-f for o,f,t,b in rows]),
        ('FACT × TIP 交互','(B−F)−(T−O)',1,[b-f-t+o for o,f,t,b in rows])]:
        lines.append(f'- {label} {formula} 为 {sum(values)/scale:+.2f} 个百分点，双侧符号翻转 p={flip(values):.6g}')
    lines+=['','符号翻转假设逐题独立且零假设下差值符号对称，按差值绝对值条件精确枚举。交互差值可取 ±2，不能直接套用二元 McNemar。下表为未校正的精确双侧 McNemar 检验。',
            '','|分层对比|仅左胜|仅右胜|差（百分点）|p|','|---|---:|---:|---:|---:|']
    for a,b in [(F,O),(B,T),(T,O),(B,F)]:
        pairs=Counter((x['win'],y['win']) for x,y in zip(data[a],data[b]))
        l,r=pairs[1,0],pairs[0,1]
        lines.append(f'|{a} vs {b}|{l}|{r}|{l-r:+}|{report.exact(l,r):.6g}|')
    lines+=['','## 席1 → 新人直接 FACT 依赖','', '按内核通过的证明记录中 semantic 引用逐证明去重计数，仅统计直接引用。','']
    for a,m in sums.items():
        x,y=m['lemma 1>N'],m['full 1>N']
        lines.append(f'- {a} 引理 {x}，整题 {y}，合计 {x+y}')
        require(a!=T or x+y==0,'T7 FACT edge')
    return '\n'.join(lines)+'\n'

transport=p.call
def cached(path,text):
    require(path.parent.name==T,'wrong arm')
    if not path.exists():
        # Interrupted requests with unknown receipt status must never be replayed.
        with path.with_suffix('.sent').open('x') as f:
            f.write(sha(text))
            f.flush()
            os.fsync(f.fileno())
    return transport(path,text)
p.call=cached

def task(row):
    q,s=row
    print(p.now(),'start',q['id'])
    p.run(q,T,s)

def main():
    with open(__file__) as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        rows=cohort()
        print('pid',os.getpid(),'100 questions 6 x 4 Lean 3',p.lean_version())
        budget.active=budget.Budget(out/rows[0][0]['id']/T,3600)
        pool=p.LeanPool()
        pool.pool.shutdown()
        pool.count=3
        pool.pool=ThreadPoolExecutor(3)
        with pool as p.lean,ThreadPoolExecutor(24) as p.net,ThreadPoolExecutor(6) as jobs:
            list(jobs.map(task,rows))
        data={a:[score(q,s,a) for q,s in rows] for a in arms}
        write(out/'report_2x2.md',render(data))
        print('report_2x2.md complete')
if __name__=='__main__':main()
