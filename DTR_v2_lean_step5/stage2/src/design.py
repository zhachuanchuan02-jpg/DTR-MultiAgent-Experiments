"""B+ fixed allocation. Times, prices, proof outcomes and filenames cannot influence the random numbers."""
from common import *
from itertools import permutations,combinations
from collections import Counter
from random import Random
D=ROOT/'data'; A=ROOT/'analysis';LOG=ROOT/'logs';STEP=LOG/'calls'
CLOSED=ROOT/'STAGE2_CLOSED'; STOP=ROOT/'DISPATCH_STOPPED'; AUTH=D/'authorization.json'
PRIOR=ROOT.parent
ARMS=('on0','on1','on2','on3','on4','off0','off2','off4')
DOM=('alg','num','dis','fun')
OPTIONS=dict(effort='low',max_tokens=4096,temperature=0.2,seed=True,format=3)
SEED='DTR-v2-Bplus-order-20261214-01'
def order(seq,label):
    v=list(seq);Random(int(sha([SEED,label]),16)).shuffle(v);return v
def arm_no(s):return (s[1:] if s.startswith('r') else s)
def branch(s):
    k=arm_no(s)
    require(k in ARMS and s in (k,'r'+k),'unapproved arm')
    return k
def repeat(s):return s.startswith('r')
def combo(seed):
    # X maps positions to physical seats, R maps seats to instructions, Z=R X.
    # All three run through a complete set of twelve even permutations, up to relabeling.
    group=[p for p in permutations(range(4)) if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2==0]
    X=order(group,[seed,'X']);R=order(group,[seed,'R'])
    def fill(i,rs,zs):
        if i==12:return []
        for r in rs:
            z=tuple(r[j] for j in X[i])
            if z in zs:continue
            res=fill(i+1,[t for t in rs if t!=r],zs|{z})
            if res is not None:return [(X[i],r,z)]+res
    rows=fill(0,R,set());require(rows is not None,'no transversal')
    s=order(range(1,5),[seed,'seats']);b=order(range(1,5),[seed,'roles'])
    out=[]
    for x,r,z in rows:
        roles=[b[r[s.index(j)]] for j in range(1,5)]
        out.append(dict(seat_order=[s[j] for j in x],role_of_seat=roles,role_order=[b[j] for j in z]))
    return out
def layout(pool):
    rows=[]
    for t in range(3):rows.extend([dict(v,repeat=t==0) for v in combo(t)])
    preference=sum([order(DOM,['cycle',i]) for i in range(9)],[])
    targets={j for domain in DOM for j in order([i for i,k in enumerate(preference) if k==domain],['repeat-positions',domain])[:3]}
    r=order(rows[:12],'interleave-repeats');others=order(rows[12:],'interleave-other')
    rows=[(r if i in targets else others).pop()for i in range(36)]
    for i,row in enumerate(rows,1):
        arms=order(ARMS,['main',i])
        rep=order(ARMS,['repeat',i])
        if arms==rep:rep=rep[1:]+rep[:1]
        row.update(index=i,priority=preference[i-1],fallback=order(DOM,['fallback',i]),
                   arms=arms,replay=['r'+x for x in rep] if row['repeat'] else [],
                   masks={a:sorted(row['seat_order'][:int(a[-1])]) for a in ARMS})
    queues={}
    for dom in DOM:
        qs=[v for v in pool if v['domain']==dom]
        by={k:order(sorted(x['id'] for x in qs if x['stratum']==k),[dom,k]) for k in ['C','B+']}
        require(len(by['C'])==17 and len(by['B+'])==10,'quotas')
        # Each 9-item bin has five/six C and three/four B+.
        st=order([3,3,4],[dom,'tiers'])
        queues[dom]=[]
        for j,n in enumerate(st):
            queues[dom]+=order([by['C'].pop() for _ in range(9-n)]+[by['B+'].pop()for _ in range(n)],[dom,'queue',j])
    return dict(slots=rows,queues=queues,seed=SEED)
def next_case(layout,attempts):
    n=sum(int(not a['solved'])for a in attempts)
    if n==36:return None
    slot=layout['slots'][n];occ=Counter(a['domain'] for a in attempts)
    picked=Counter(a['domain'] for a in attempts if not a['solved'])
    active=[k for k in slot['fallback'] if occ[k]<len(layout['queues'][k])]
    if not active:return None
    d=slot['priority'] if slot['priority'] in active else min(active,key=lambda k:picked[k])
    return dict(id=layout['queues'][d][occ[d]],domain=d,slot=n+1,attempt=len(attempts)+1,
                priority=slot['priority'],roles=slot['role_of_seat'],mask_order=slot['seat_order'])
def derive_q(q,assignment):
    assert q['id']==assignment['id'] and q['domain']==assignment['domain']
    return dict(q,assignment=assignment)
def reset_set(q,arm):
    if arm=='prefix':return set()
    j=int(branch(arm)[-1]);v=q['assignment']['mask_order']
    require(sorted(v)==[1,2,3,4],'seat order')
    out=set(v[:j]);require(len(out)==j,'dose')
    return out
def pinned():
    p=read(D/'plan.json')
    require(sha(p)==(D/'plan.sha256').read_text().strip() and p['stage']=='Stage 2 B+','bad plan')
    for k,v in p['hashes'].items():require(fhash(ROOT/k)==v,'bad pin '+k)
    return p
def queue(p,selected):
    schedule=[]
    for x in selected:
        slot=p['design']['slots'][x['slot']-1]
        schedule.extend([(x['id'],a) for a in slot['arms']+slot['replay']])
    return schedule
def qmap():
    return {q['id']:q for q in read(D/'pool.json')}
def case_map():
    qs=qmap()
    return {a.stem:derive_q(qs[a.stem],read(a)) for a in (D/'assign').glob('*.json')}
