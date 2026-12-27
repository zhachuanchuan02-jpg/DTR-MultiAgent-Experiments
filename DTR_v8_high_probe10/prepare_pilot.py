import json,random,hashlib
from pathlib import Path
from collections import Counter

ROOT=Path(__file__).resolve().parent
REF=ROOT/'_v7_ref'/'run'
LOCK=ROOT/'pilot30_cohort.json'
DOM=('alg','num','dis','fun')
SEED=20261226

def read(p):
    return json.loads(p.read_text())

def save(p,data):
    tmp=p.with_suffix(p.suffix+'.tmp')
    tmp.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
    tmp.replace(p)

def pool():
    return {p['id']:p for p in read(REF/'plan.json')['pool']}

def sample():
    problems=pool()
    ids=sorted(i for i in read(REF/'cohort.json') if i.startswith('H'))
    assert len(set(ids))==len(ids)==60
    groups={d:[i for i in ids if problems[i]['domain']==d] for d in DOM}
    counts={d:len(g) for d,g in groups.items()}
    assert sum(counts.values())==60
    sizes={d:n//2 for d,n in counts.items()}
    for d in sorted(DOM,key=lambda d:-(counts[d]%2))[:30-sum(sizes.values())]:
        sizes[d]+=1
    rng=random.Random(SEED)
    chosen=[i for d in DOM for i in rng.sample(groups[d],sizes[d])]
    rng.shuffle(chosen)
    return dict(seed=SEED,algorithm='Hamilton n/2, ties and traversal alg,num,dis,fun. Python Random(seed).sample sorted IDs per domain, then shuffle combined once with same RNG.',population=counts,counts=sizes,pids=chosen,sha256={n:hashlib.sha256((REF/n).read_bytes()).hexdigest() for n in ('plan.json','cohort.json')})

def locked():
    data=read(LOCK)
    if data!=sample(): raise ValueError('cohort mismatch')
    return data['pids']

def export():
    ids=locked()
    wins=read(REF/'metrics.json')['wins']
    result={}
    for arm in [*wins,'T7_keep1_tip_only']:
        records={}
        for pid in ids:
            path=REF/pid/arm
            if arm.startswith('T7') and not (path/'r5.json').exists():continue
            first=None
            tokens=budget=0
            for r in range(3,6):
                items=read(path/f'r{r}.json')['body']['items']
                cost=sum(read(path/f'r{r}s{i}.reply')['usage']['total_tokens'] for i in range(1,5))
                tokens+=cost
                if not first:budget+=cost
                if any(e['verified'] for e,_,_ in items):first=first or r
            if arm in wins: assert bool(first)==(pid in wins[arm])
            records[pid]=dict(win=pid in wins[arm] if arm in wins else bool(first),first=first,tokens=tokens,early_tokens=budget)
        if records:
            result[arm]=dict(wins=[i for i,x in records.items() if x['win']],records=records)
            print(arm,len(result[arm]['wins']),len(records))
    save(ROOT/'baseline_v7_pilot30.json',result)

if __name__=='__main__':
    if not LOCK.exists():
        with LOCK.open('x') as f:json.dump(sample(),f,indent=2)
    export()
