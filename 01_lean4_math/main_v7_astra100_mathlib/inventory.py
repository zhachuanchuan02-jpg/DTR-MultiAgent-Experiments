"""Pool assembly from historical Lean receipts only."""
from verifier import check_target
from common import *
from collections import Counter

def inventory():
    def load(name,n):
        data=list(map(json.loads,Path('/tmp/'+name+'.jsonl').read_text().splitlines()))
        require(len(data)==n,'source length')
        return data
    hard=load('v6_hard_pool_180',180)
    v4=load('v4_main_120',120)+load('v4_exp_80',80)
    ds=ROOT.parent/'DTR_v7_fact_only_ds100'
    wins=read(ds/'run/metrics.json')['wins']
    require(set(wins)==set(ARMS),'arms')
    ids=set(read(ds/'run/cohort.json'))-set().union(*wins.values())
    failed=[q for q in read(ds/'pool/eligible.json') if q['id'] in ids]
    require(len(failed)==len(ids)==75,'DS floor')
    fields='args binders decl_sha domain goal id opens type_hash'.split()
    groups={d:[] for d in DOM}
    seen=set()
    for q in sorted(hard,key=lambda q:-q['proof_chars'])+v4+failed:
        check_target(q)
        keys={('id',q['id']),('sha',q['decl_sha'])}
        if keys&seen:continue
        seen.update(keys)
        groups[q['domain']].append({k:q[k] for k in fields})
    return [dict(q,position=i*4+j+1,assignment=dict(roles=[1,2,3,4]))
            for i,group in enumerate(zip(*groups.values())) for j,q in enumerate(group)]

def audit(rows):
    require(rows==inventory() and len(rows)>=350,'pool drift')
    for k in ('id','decl_sha'):
        require(len({q[k] for q in rows})==len(rows),'duplicate')
    for i,q in enumerate(rows):
        check_target(q)
        require(q['domain']==DOM[i%4] and q['type_hash'],'order or missing type receipt')

if __name__=='__main__':
    a=inventory()
    audit(a)
    p=ROOT/'pool/eligible.json'
    pin(p,a)
    write(p.with_name('digest'),fhash(p)+'\n')
    print(len(a),Counter(q['domain'] for q in a),Counter(q['id'][:1] for q in a))
