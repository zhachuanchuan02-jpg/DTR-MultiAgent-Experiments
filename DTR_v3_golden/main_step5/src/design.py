"""Outcome-blind main Step-5 design. The only target inputs are the locked main files."""
from base import *
from verifier import declaration,check_target
from collections import Counter
from itertools import combinations,permutations
import random
SEATS=(1,2,3,4)
ARMS=tuple(x+str(k) for x in ('on','off') for k in range(5))
DOM=('alg','num','dis','fun')
OPTIONS=dict(effort='low',max_tokens=4096,temperature=0.2,seed=True,format=3)
INPUTS={'SHA256SUMS':'1bf94784b5b01cdef3f8ba139cb27bbb956b1d8619b8af658ef16e4092d525ad',
'probe_run/SHA256SUMS':'a3893445911ec76c17c7d86334c65278fa1f59b34c2a8eae176274999eae4f4f',
'pool/stage2_pool.jsonl':'92a2d1b438ac298f3b0a5b65dd019d3e171be9e9d040bbcb9fc7bfbd99aa5867',
'solver/stage2_pool.jsonl':'6ba00b15bba924683188d17384e100afaaf1cf920be6d78adf688f113cf4d0ae'}
LABEL='DTR-v3-MAIN-Step5-150x10-20261215-a'
PAIRS=list(combinations(SEATS,2))
CAP=dict(alg=38,num=38,dis=37,fun=37)
def rand(*args):return random.Random(int(sha([LABEL,*args]),16))
def perm(li,g):
    a=list(li);g.shuffle(a);return a
def roles():
    out={}
    for j,d in enumerate(DOM):
        for k in range(20):
            g=rand('roles',d,k)
            values=perm(SEATS,g)
            for t,r in enumerate(perm(range(4),g)):
                out[16*k+4*t+j+1]=values[r:]+values[:r]
    return out
def params(s):
    depth=0;args=[]
    for j,x in enumerate(s):
        if x in '({':
            if depth==0:args+=s[j+1:].split(':',1)[0].split()
            depth+=1
        elif x in ')}':depth-=1
        elif not depth:require(x.isspace(),'unexpected parameter')
    require(not depth and len(set(args))==len(args) and all(re.fullmatch(r"[\w'₀-₉]+",n) and n!='_' for n in args),'binder parser')
    return args
def get_questions():
    for name,h in INPUTS.items():require(fhash(V3/name)==h,'input changed '+name)
    cat=rows(V3/'pool/stage2_pool.jsonl');bare=rows(V3/'solver/stage2_pool.jsonl')
    require(len(cat)==len(bare)==320,'not 320')
    out={};pool_roles=roles()
    for i,(m,t) in enumerate(zip(cat,bare),1):
        p=f'M{i:03d}'
        require(m['position']==i and m['split']=='stage2_pool' and m['domain']==DOM[(i-1)%4],'cross partition')
        require(set(t)=={'binders','opens','goal'} and all(m[k]==v for k,v in t.items()) and sha(t)==m['bare_sha256'],'unapproved input')
        q=dict(t,id=p,source_id=m['id'],domain=m['domain'],args=params(t['binders']),decl_sha=m['decl_sha'],type_hash=m['type_hash'],assignment={'roles':pool_roles[i]})
        check_target(q);out[p]=q
    for key in ('decl_sha','type_hash','source_id'):require(len({q[key] for q in out.values()})==320,'duplicate '+key)
    return out
QS=get_questions()
def slot_table():
    # Every block of six is a random permutation of the six seat pairs.
    # Balance which seat is first and last in each 12-slot block.
    out=[];seen=Counter()
    for j in range(13):
        g=rand('mask',j)
        pairs=perm(PAIRS,g)+perm(PAIRS,g)
        def orient(ab):
            while True:
                a=[perm(x,g) for x in ab]
                if Counter(s[0] for s in a)==Counter({k:3 for k in SEATS}) and max(Counter(v[0] for v in a[:6]).values())<=2 and len(set(v[0] for v in a[:6]))==4:return a
        left=orient(pairs);right=orient([sorted(set(SEATS)-set(x)) for x in pairs])
        for l,h in zip(left,right):
            pos=len(out)+1
            if pos>150:return out
            order=l+h
            def arm_order(kind):
                r=rand(kind,(pos-1)//10);seq=perm(ARMS,r);off=perm(range(10),r)[(pos-1)%10]
                return seq[off:]+seq[:off]
            out.append(dict(slot=pos,mask_order=order,half=sorted(l),main=arm_order('main'),repeat=['rep_'+a for a in arm_order('repeat')]))
    return out
SLOTS=slot_table()
REPEAT_PRIORITY={''.join(map(str,ab)):perm([s['slot'] for s in SLOTS if s['half']==list(ab)],rand('repeat-index',ab)) for ab in PAIRS}
def repeats(n):
    values=[[x for x in s if x<=n] for s in REPEAT_PRIORITY.values()]
    return sorted([s for seq in values for s in seq[:3]])
def branch(a):return a.removeprefix('rep_')
def resets(arm,plan):
    if arm=='prefix':return []
    require(branch(arm) in ARMS,'unknown arm')
    return sorted(plan['mask_order'][:int(arm[-1])])
def choose(unsolved):
    free=[p for p in QS if p in set(unsolved)]
    kept=[];fallback=[];ct=Counter()
    for p in free:
        d=QS[p]['domain'];ct[d]+=1
        (kept if ct[d]<=CAP[d] else fallback).append(p)
    return sorted((kept+fallback)[:150])
def selection():
    origins={};free=[]
    for p,q in QS.items():
        x=read(DATA/'frozen'/(p+'.json'))
        require(sha(x['body'])==x['sha'] and x['body']['q']==q,'snapshot mismatch')
        if not x['body']['solved']:free.append(p)
        origins[p]=x['sha']
    ids=choose(free);rep=repeats(len(ids))
    return dict(unsolved=free,selected=ids,origins=origins,repeat_slots=rep,repeated=[ids[k-1] for k in rep],
        allocation={p:SLOTS[i] for i,p in enumerate(ids)},counts=dict(Counter(QS[p]['domain'] for p in ids)))
def locked_design():
    return dict(label=LABEL,questions=QS,inputs=INPUTS,priority=list(QS),quota=CAP,slots=SLOTS,
        repeat_priority=REPEAT_PRIORITY,repeats_if_150=repeats(150),choices={str(i):repeats(i) for i in range(151)},
        arms=ARMS,stage2_max=150,heldout=0,probe=0,options=OPTIONS,prefix_rounds=2,suffix_rounds=3,seats=4,lanes=3,
        budget=dict(warning=2000,hard=2200,min_stage3=2400,reserve_attempt='0.10',retry_factor='1.05'),
        statistics=dict(bootstrap=20000,seed=20261215,holm=6,primary='max of one-sided exact on2>on0 and on2>on4',cuts=[.5,.75,1,1.25]))
