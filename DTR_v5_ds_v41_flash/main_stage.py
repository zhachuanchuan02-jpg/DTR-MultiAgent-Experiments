"""Explicit main invocation only, after the design has been reviewed."""
from protocol import *
import itertools
def slots():
    result=[]
    for j in range(25):
        for pair in PAIRS:
            a,b=map(int,pair)
            c,d=sorted(set(SEATS)-{a,b})
            order=[a,b,c,d] if j%2==0 else [b,a,d,c]
            n=len(result)+1
            queues={block:sorted(ARMS,key=lambda a:sha(['ds41',block,n,a])) for block in ('primary','repeat')}
            result.append(dict(slot=n,queues=queues,masks=[order[:k] for k in range(5)],pair=pair,repeat=j in (3,12,21)))
    return sorted(result,key=lambda x:sha(['assignment',x['slot']]))
def run(qs,teams,arm):
    design=read(ROOT/'phase2.json')
    quota=design['entry']
    require(set(quota)==set(SOURCES) and sum(quota.values())==150 and min(quota.values())>=0,'entry quotas')
    pin(ROOT/'main/design.json',design)
    chosen=[]
    for s in SOURCES:
        group=sorted([q for q in qs if q['source']==s],key=lambda q:sha(['screen',q['decl_sha']]))
        bydomain={d:[q for q in group if q['domain']==d] for d in DOM}
        group=[q for row in itertools.zip_longest(*bydomain.values()) for q in row if q]
        eligible=[]
        for j in range(0,len(group),3):
            if len(eligible)>=quota[s]:break
            for q,snap0 in zip(group[j:j+3],teams.map(arm,group[j:j+3])):
                if not snap0['body']['solved']:eligible.append((q,snap0))
        require(len(eligible)>=quota[s],'not enough unsolved questions in '+s)
        chosen+=eligible[:quota[s]]
    plan=list(zip(chosen,slots()))
    pin(ROOT/'main/plan.json',[dict(id=q['id'],origin=x['sha'],**slot) for (q,x),slot in plan])
    for block in ('primary','repeat'):
        def run_slot(row):
            (q,x),slot=row
            for a in slot['queues'][block]:arm(q,block,a,slot,x)
        list(teams.map(run_slot,[row for row in plan if block=='primary' or row[1]['repeat']]))
