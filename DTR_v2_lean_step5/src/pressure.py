"""Conditional additional anchors. No change to the original locked 14/86.
The queue is extended only if the completed prefix outcome reaches the
ceiling threshold fixed after the first three pilots."""
from pool import *
SPEC={'F3244':'实直线非扩张周期点','F0666':'四项分式与乘积上界'}
def prepare():
    a=read(D/'calibration.json')+read(D/'held_out.json')
    scr={x['id']:x for x in rows(D/'formal_screen.jsonl')}
    b=[]
    for i,title in SPEC.items():
        q=next(q for q in frame() if q['id']==i)
        s=scr[i]
        require(s['eligible'] and set(s['tests'])==set(TRIVIAL) and s['decl_sha']==q['decl_sha'],'hard anchor not screened')
        b.append(dict(**q,type_hash=s['type_hash'],stratum='C',family=title,alpha_sha=sha(normal(q)),skeleton_sha=sha(normal(q,True)),split='conditional_calibration'))
    for k in ('id','decl_sha','family','type_hash','raw_sha','alpha_sha','skeleton_sha'):
        require(len({q[k] for q in a+b})==102,'overlap')
    out=dict(base=fhash(D/'gate1_plan.json'),criterion='at least 12 solved of first 14',anchors=b)
    put(D/'pressure_rule.json',out,locked=True)
    return out
def activated():
    p=D/'pressure_active.json'
    if not p.exists():return []
    spec=read(D/'pressure_rule.json');a=read(p)
    require(a['spec']==sha(spec) and spec['base']==fhash(D/'gate1_plan.json'),'changed extension data')
    ids=read(D/'gate1_plan.json')['order']
    qsets=[read(ROOT/'logs/runs'/i/'prefix.json') for i in ids]
    require(sha(qsets)==a['results_sha'] and len(qsets)==14 and sum(x['solved'] for x in qsets)>=12,'condition not met')
    require([q['id'] for q in spec['anchors']]==list(SPEC),'different anchors')
    return spec['anchors']
def decide():
    spec=prepare()
    qs=[read(ROOT/'logs/runs'/i/'prefix.json') for i in read(D/'gate1_plan.json')['order']]
    n=sum(x['solved'] for x in qs)
    print('first 14 solved',n,'pressure trigger',n>=12)
    if n>=12:
        put(D/'pressure_active.json',dict(spec=sha(spec),results_sha=sha(qs)),locked=True)
        print('activation:',[q['id'] for q in activated()])
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='decide':decide()
    else:
        spec=prepare()
        print(sha(spec),[show(q) for q in spec['anchors']])
