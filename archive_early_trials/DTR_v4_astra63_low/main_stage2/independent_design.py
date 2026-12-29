"""Independent reconstruction from raw rows, rational deficits and enumerated pairs."""
from common import *
from fractions import Fraction
from collections import Counter
import itertools

def verify_design(p,inputs):
    def h(*args):
        return hashlib.sha256(json.dumps([VERSION,POOL,*args],ensure_ascii=False,separators=(',',':')).encode()).hexdigest()
    source=inputs['sources']
    banks={d:[] for d in DOM}
    for j,line in enumerate((ROOT/'pool/main_pool_120.jsonl').read_bytes().splitlines()):
        r=json.loads(line)
        q=r['id']
        require(q==f'V4M{j+1:03}' and sha(f"theorem DtrGoal {r['binders']} : {r['goal']} := by")==r['decl_sha'],'target drift')
        banks[r['domain']].append({**brief(r),'source':source[q],'object_sha':sha(r),'line_sha':sha(line),
            'roles':[(j+j//4+i)%4+1 for i in range(4)]})
    reconstructed=[None]*120
    for pos,(d,bank) in enumerate(banks.items()):
        numbers=Counter(x['source'] for x in bank)
        require(numbers==dict(zip(SOURCES,CROSS[pos])),'stratum counts')
        remain=sorted(bank,key=lambda x:(h('within',x['id']),x['id']))
        for k in range(30):
            counts=Counter(x['source'] for x in remain)
            score={s:Fraction((k+1)*numbers[s],30)-(numbers[s]-counts[s]) for s in counts}
            candidates=[s for s in score if score[s]==max(score.values())]
            preferred=sorted(candidates,key=lambda s:(h('source',d,k+1,s),s))[0]
            row=next(x for x in remain if x['source']==preferred)
            remain.remove(row)
            reconstructed[k*4+pos]=dict(row,domain_rank=k+1,rank=k*4+pos+1)
    require(canonical(p['index'])==canonical(reconstructed),'independent screening order mismatch')
    grid=[]
    for wave in (1,2):
        wave_grid=[]
        for x,y in itertools.combinations(range(4),2):
            label=f'{x+1}{y+1}'
            for z,d in enumerate(DOM):
                wave_grid.append([label,d,1])
                if (z in (x,y) and wave==1) or (z not in (x,y) and wave==2):
                    wave_grid.append([label,d,2])
        for label,d,c in sorted(wave_grid,key=lambda a:(h('slot',wave,*a),*a)):
            grid.append(dict(pair=label,domain=d,copy=c,slot=len(grid)+1,wave=wave,repeat=False))
    for pair in PAIRS:
        wanted={0,1}
        for wave in (1,2):
            cells=[g for g in grid if g['wave']==wave and g['pair']==pair]
            for g in cells:
                orientation=int(sum(h('orient',v['slot'])<h('orient',g['slot']) for v in cells)>=3)
                order=sorted(SEATS,key=lambda i:(str(i) not in pair,-i if orientation else i))
                g.update(orientation=orientation,order=order,masks=[order[0:t] for t in range(5)])
            pick=sorted((g for g in cells if g['orientation'] in wanted),key=lambda g:h('repeat',g['slot']))[0]
            wanted.discard(pick['orientation'])
            pick['repeat']=True
    for g in grid:
        for block in ['primary']+['repeat']*int(g['repeat']):
            tag=g['slot']
            g.setdefault('queues',{})[block]={'arms':[a for _,a in sorted((h('arm',block,tag,a),a) for a in ARMS)],
                      'seats':{str(t):[i for _,i in sorted((h('seat',block,tag,t,i),i) for i in SEATS)] for t in (3,4,5)}}
    require(canonical(p['slots'])==canonical(grid),'independent masks/repeats/queue mismatch')
    require(p['arms']==list(ARMS) and p['model']==MODEL and p['effort']=='low','model/arm drift')

def independent_enrollment(plan,solved):
    """Walk rank queues, validating gaps, cohort and exact order independently."""
    ranks=plan['index']
    pools={d:iter([r['id'] for r in ranks if r['domain']==d]) for d in DOM}
    needs={d:[s['slot'] for s in plan['slots'] if s['domain']==d] for d in DOM}
    groups=[]
    enrolled={}
    seen=set()
    while True:
        ids=[next(pools[d],None) for d in DOM if needs[d]]
        ids=[q for q in ids if q]
        if not ids:break
        groups.append(ids)
        for q in ids:
            require(q in solved,'missing required prefix '+q)
            d=next(r['domain'] for r in ranks if r['id']==q)
            if not solved[q]:enrolled[needs[d].pop(0)]=q
            seen.add(q)
    gaps=sum(needs.values(),[])
    for x in ranks:
        if not gaps:break
        q=x['id']
        if q in seen:continue
        require(q in solved,'replacement missing '+q)
        groups.append([q])
        seen.add(q)
        if not solved[q]:enrolled[gaps.pop(0)]=q
    require(not gaps and len(enrolled)==72 and seen==set(solved),'selection denominator or overscreen')
    return groups,enrolled

def verify_extension(index,sources):
    """Rebuild the second interleave from physical rows via fractional deficits."""
    ranks=[]
    for j,line in enumerate((BASE/'expansion/expansion_pool.jsonl').read_bytes().splitlines()):
        r=json.loads(line);q=r['id']
        require(q==f'V4X{j+1:03}' and sources[q] in ['PutnamBench','FormalMATH'] and
                sha(f"theorem DtrGoal {r['binders']} : {r['goal']} := by")==r['decl_sha'],'independent extension identity')
        ranks.append(dict(**brief(r),source=sources[q],line_sha=sha(line),object_sha=sha(r),
                          roles=[1+((j+120)//4+j+i)%4 for i in range(4)]))
    require(len(index)==200 and Counter(x['domain'] for x in ranks)==dict(alg=32,num=20,fun=16,dis=12),'extension distribution')
    remaining=sorted(ranks,key=lambda x:(H('within',x['id']),x['id']))
    out=[]
    for round_no in range(1,33):
        for d in DOM:
            active=[r for r in remaining if r['domain']==d]
            if not active:continue
            initial=Counter(r['source'] for r in ranks if r['domain']==d)
            left=Counter(r['source'] for r in active)
            reward={s:Fraction(round_no*initial[s],sum(initial.values()))-initial[s]+left[s] for s in left}
            chosen=min((s for s in left if reward[s]==max(reward.values())),key=lambda s:(H('source',d,round_no,s),s))
            row=next(x for x in active if x['source']==chosen)
            remaining.remove(row)
            out.append(dict(row,domain_rank=30+round_no,rank=121+len(out)))
    require(out==index[120:] and not remaining,'independent extension order mismatch')
