"""Locked deterministic design and batch-wise accrual. No transport dependencies."""
from common import *
from collections import Counter,defaultdict
from verifier import check_target
import csv,itertools

def pool_rows(plan=None):
    p=ROOT/'pool/main_pool_120.jsonl'
    require(fhash(p)==POOL,'main pool drift')
    rows=[]
    for j,line in enumerate(p.read_bytes().splitlines()):
        q=strict_load(line)
        require(q['id']==f'V4M{j+1:03d}' and set(q)=={'id','domain','decl_sha','type_hash','args','goal','opens','binders'},'pool identity')
        check_target(q)
        require(q['type_hash'].isdigit() and q['domain'] in DOM,'bad type/domain')
        q.update(line_sha=sha(line),object_sha=sha(q),assignment={'roles':[1+((i-1+j//4+j%4)%4) for i in SEATS]})
        rows.append(q)
    require(len(rows)==120 and Counter(x['domain'] for x in rows)==dict.fromkeys(DOM,30),'domain quota')
    if plan and 'expansion' in plan:
        rows.extend(expansion_rows())
        require({x['id']:x['line_sha'] for x in rows}=={r['id']:r['line_sha'] for r in plan['index']},'expanded pool mismatch')
    return {x['id']:x for x in rows}

def prepare_inputs():
    """Sole extractor. Retain source strata and digests, never the names or raw provenance."""
    qs=pool_rows()
    with (ROOT/'pool/manifest.csv').open(encoding='utf-8',newline='') as f:
        manifest=list(csv.DictReader(f))
    rows={x['id']:x for x in manifest if x['id'].startswith('V4M')}
    require(len(rows)==sum(r['id'].startswith('V4M') for r in manifest)==120 and
            rows=={k:brief(q) for k,q in qs.items()},'manifest mismatch')
    src={}
    names=defaultdict(set);stems=defaultdict(set)
    whole=set()
    with (ROOT/'audit/provenance_private.jsonl').open('rb') as f:
        for line in f:
            x=strict_load(line)
            q=x['id']
            if not q.startswith('V4M'):continue
            require(q not in src and q in qs and all(x[a]==qs[q][a] for a in
                ('args','opens','binders','goal','decl_sha')),'private mapping mismatch')
            src[q]=x['source']
            for field in ('name','alias'):
                if x.get(field):
                    word=''.join(x[field].lower().split())
                    require(len(word)>=6,'short forbidden name')
                    names[len(word)].add(sha(word))
                    stems[sha(word[:6])].add(len(word))
            if x.get('solution_sha'): whole.add(x['solution_sha'])
    require(set(src)==set(qs),'incomplete provenance')
    check_cross(qs,src)
    return dict(sources=src,shield={'names':{str(n):sorted(v) for n,v in names.items()},
        'stems':{h:sorted(v) for h,v in stems.items()},'whole_proof_sha':sorted(whole),'fragments':[],'coverage':
        '120 target allow-list, supplied names and aliases, source/year/path patterns. Only supplied whole-solution digests. No full reference-fragment coverage.'})

def check_cross(qs,src):
    for d,v in zip(DOM,CROSS):
        require(Counter(src[q] for q in qs if qs[q]['domain']==d)==dict(zip(SOURCES,v)),'source cross-tab '+d)

def schedule(qs,sources):
    queues={}
    for domain in DOM:
        bins={s:sorted([q for q in qs if sources[q]==s and qs[q]['domain']==domain],
            key=lambda q:(H('within',q),q)) for s in SOURCES}
        sizes={s:len(ls) for s,ls in bins.items()}
        queues[domain]=[]
        n=Counter()
        for t in range(1,31):
            s=min((j for j in bins if bins[j]),key=lambda j:
                  (30*n[j]-t*sizes[j],H('source',domain,t,j),j))
            n[s]+=1
            queues[domain].append(bins[s].pop(0))
    index=[]
    for rank in range(1,31):
        for d in DOM:
            q=qs[queues[d][rank-1]]
            index.append(dict(**brief(q),source=sources[q['id']],line_sha=q['line_sha'],object_sha=q['object_sha'],
                roles=q['assignment']['roles'],rank=len(index)+1,domain_rank=rank))
    return index

def allocation():
    slots=[]
    for w in [1,2]:
        items=[]
        for pair in PAIRS:
            for pos,domain in enumerate(DOM,1):
                extra=(str(pos) in pair)==(w==1)
                for copy in range(1,2+int(extra)):
                    items.append((H('slot',w,pair,domain,copy),pair,domain,copy))
        for _,pair,d,n in sorted(items):
            slots.append(dict(slot=len(slots)+1,wave=w,pair=pair,domain=d,copy=n,repeat=False))
    for pair in PAIRS:
        first=None
        for w in [1,2]:
            group=sorted([s for s in slots if s['wave']==w and s['pair']==pair],
                         key=lambda s:(H('orient',s['slot']),s['slot']))
            a,b=map(int,pair)
            c,d=sorted(set(SEATS)-{a,b})
            for j,s in enumerate(group):
                order=[a,b,c,d] if j<3 else [b,a,d,c]
                s.update(orientation=int(j>=3),order=order,masks=[order[:k] for k in range(5)])
            rep=min([s for s in group if s['orientation']!=first],
                    key=lambda s:(H('repeat',s['slot']),s['slot']))
            first=rep['orientation']
            rep['repeat']=True
    for s in slots:
        for block in (['primary','repeat'] if s['repeat'] else ['primary']):
            s.setdefault('queues',{})[block]=dict(arms=sorted(ARMS,key=lambda a:(H('arm',block,s['slot'],a),a)),
                seats={str(r):sorted(SEATS,key=lambda i:(H('seat',block,s['slot'],r,i),i)) for r in (3,4,5)})
    check_slots(slots)
    return slots

def check_slots(slots):
    require([s['slot'] for s in slots]==list(range(1,73)),'slot range')
    require(Counter((s['domain'],s['pair']) for s in slots)==dict.fromkeys(itertools.product(DOM,PAIRS),3),'crossed slots')
    for w in (1,2,0):
        group=[s for s in slots if (s['wave']==w if w else s['repeat'])]
        require(Counter(s['pair'] for s in group)==dict.fromkeys(PAIRS,6 if w else 2),'pair quota')
        if w:require(Counter(s['domain'] for s in group)==dict.fromkeys(DOM,9),'wave balance')
        for k in (1,2,3,4):
            require(Counter(i for s in group for i in s['masks'][k])==dict.fromkeys(SEATS,k*(9 if w else 3)),'seat balance')
    for s in slots:
        require(sorted(s['order'])==list(SEATS) and s['masks']==[s['order'][:k] for k in range(5)] and
                ''.join(map(str,sorted(s['order'][:2])))==s['pair'],'non-nested')
    require(len({(s['pair'],s['orientation']) for s in slots if s['repeat']})==12,'repeat directions')

def accrue(index,slots,done):
    """done maps screened IDs to solved booleans. Include only committed batches."""
    require(set(done)<={r['id'] for r in index} and all(type(v)==bool for v in done.values()),'bad accrual map')
    assigned={}
    deficits=[]
    batch=[]
    for d in DOM:
        local=[a for a in index if a['domain']==d]
        open_ids=[a['id'] for a in local if a['id'] not in done]
        lost=[a['id'] for a in local if done.get(a['id']) is False][:18]
        ids=[a['slot'] for a in slots if a['domain']==d]
        assigned.update(zip(ids,lost))
        if len(lost)<18:
            deficits.extend(ids[len(lost):])
            if open_ids:batch.append(open_ids[0])
    if batch:return batch,assigned,deficits
    # No speculative replacement before all four domain queues reached quota or exhaustion.
    if deficits:
        extras=[a['id'] for a in index if done.get(a['id']) is False and a['id'] not in assigned.values()]
        assigned.update(zip(deficits,extras))
        deficits=deficits[len(extras):]
        if deficits:
            batch=[a['id'] for a in index if a['id'] not in done][:1]
    return batch,assigned,deficits

def screen_history(index,slots,snapshots):
    done={}
    batches=[]
    while True:
        batch,assigned,gaps=accrue(index,slots,done)
        if not batch or any(q not in snapshots for q in batch):
            require(set(snapshots)-set(done)<=set(batch),'out-of-order screening')
            return done,batches,batch,assigned,gaps
        batches.append(batch)
        for q in batch:done[q]=snapshots[q]['body']['solved']

def lock_b(plan,snapshots):
    ix=plan['index']
    done,batches,batch,assigned,gaps=screen_history(ix,plan['slots'],snapshots)
    require(not batch and not gaps and len(assigned)==len(set(assigned.values()))==72,'selection incomplete',Amendment)
    info={r['id']:r for r in ix}
    summary=[]
    private=[]
    for s in plan['slots']:
        n=s['slot']
        q=assigned[n]
        row=info[q]
        body=check_sha(snapshots[q],q)
        require(not done[q] and body['question']==q and body['target']==row['decl_sha'],'ineligible prefix '+q)
        summary.append(dict(slot=n,id=q,snapshot_sha=snapshots[q]['sha'],repeat=s['repeat']))
        private.append(dict(slot=n,id=q,planned=s['domain'],actual=row['domain'],source=row['source'],
            reason='domain exhausted' if row['domain']!=s['domain'] else 'within quota',roles=row['roles']))
    counts={}
    for block in ('primary','repeat'):
        for k in range(5):
            counts[block+str(k)]=[sum(1 for s,r in zip(plan['slots'],private) if block in s['queues']
                for i in s['masks'][k] if r['roles'][i-1]==role) for role in SEATS]
            require(sum(counts[block+str(k)])==k*(72 if block=='primary' else 12),'role denominator')
    return sealed(dict(plan=plan_id(plan),enrolled=summary,screened={q:snapshots[q]['sha'] for q in done},
        batches=batches,private=private,deviations=sum(x['planned']!=x['actual'] for x in private),
        role_clearances=counts))

def gap_table(plan,snaps):
    done,_,batch,assigned,gaps=screen_history(plan['index'],plan['slots'],snaps)
    require(not batch and len(done)==len(plan['index']) and gaps,'no final gap')
    actual=[r for r in plan['index'] if not done[r['id']]]
    return dict(N=len(actual),maximum_multiple_6=6*(len(actual)//6),unfilled=gaps,
        domains=Counter(x['domain'] for x in actual),sources=Counter(x['source'] for x in actual),
        cells=Counter(x['domain']+'/'+x['source'] for x in actual),status='written amendment required')

def suffix_keys(plan,b,phase):
    for s,e in zip(plan['slots'],b['enrolled']):
        for block in ('primary','repeat'):
            if (block=='primary' and s['wave']==phase) or (phase==2 and block=='repeat' and s['repeat']):
                for a in s['queues'][block]['arms']:
                    for r in (3,4,5):
                        for i in s['queues'][block]['seats'][str(r)]:
                            yield key(e['id'],block,a,r,i)

def stats_plan():
    return dict(primary='Y any full acceptance in 12 seats, N=72 primary only. one-sided on2 vs on0 AND on4 exact binomial right tails, p=max, both differences positive',
        alpha='0.05',gamma='on-off k minus on-off j for k=1,2,3 and j=0,4, centered two-sided +1, degenerate p=1, Holm by (p,k,j)',
        bootstrap={'B':20000,'domains':list(DOM),'iteration_start':0,'draw_start':0,'within':'actual domain, slot ascending, H modulo n','digest':'SHA256 row-major concatenated one-byte slot numbers, 1-based',
                   'interval':'nearest rank ceil(Bp), 0.025/0.975','rounding':'12 decimals half-even'},
        units={'repeat':'paired question, one-stage paired bootstrap over 12 slots','role':'fixed original pool position','strategy':'template ordered tactics without comments, nonempty action, both-empty NA','knowledge':'origin + slot + block + declaration, direct kernel and transitive vs lexical, normalized rederivation proxy'},
        thresholds={'seat':{'output':[250,400,600,1000,None],'total':[4000,8000,12000,16000,24000,None]},
            'arm':{'output':[2000,3200,4800,8000,12000,24000,None],'total':[40000,80000,120000,160000,240000,None]}},
        paths=['suffix','deployment'],prefix='one deployment prefix, real project ledger once per screened ID',
        censor='seat requires own and complete prior rounds. cumulative fixed (round,seat) and whole round. unknown bounds, no skips',
        savings='full vs first winning round including all four. dispatch through verification and serial reference',
        mechanism='unreset and reset same-seat vs k0, question first, all/3/4-5. role, fact, referral, tactics. descriptive only',
        sensitivity=['source','actual domain','slot wave','strict quota'],repeat='paired flip, Hamming, categories, slot wave, question resampling',
        no_stage3=True)

EXP_COUNTS={'alg':32,'num':20,'fun':16,'dis':12}
XP=BASE/'expansion'

def expansion_rows():
    rows=[]
    for j,line in enumerate((XP/'expansion_pool.jsonl').read_bytes().splitlines(),120):
        q=strict_load(line)
        require(q['id']==f'V4X{j-119:03}' and set(q)=={'id','domain','decl_sha','type_hash','args','goal','opens','binders'},'extension identity')
        check_target(q)
        require(q['type_hash'].isdigit() and q['domain'] in DOM,'extension type/domain')
        rows.append(dict(q,line_sha=sha(line),object_sha=sha(q),assignment={'roles':[1+((i-1+j//4+j%4)%4) for i in SEATS]}))
    require(len(rows)==80 and Counter(q['domain'] for q in rows)==EXP_COUNTS,'extension quota')
    with (XP/'manifest.csv').open(encoding='utf-8',newline='') as f:
        require(list(csv.DictReader(f))==[brief(q) for q in rows],'extension manifest mismatch')
    return rows

def append_queue(locked,rows,sources):
    # Continue the hash interleave within the new batch. No old ranks are recomputed.
    index=list(locked)
    by_domain={}
    for d in DOM:
        bank={s:sorted([r for r in rows if r['domain']==d and sources[r['id']]==s],
              key=lambda r:(H('within',r['id']),r['id'])) for s in SOURCES}
        n=EXP_COUNTS[d];used=Counter();sizes={s:len(v) for s,v in bank.items()}
        queue=[]
        for t in range(1,n+1):
            src=min((s for s in bank if bank[s]),key=lambda s:(n*used[s]-t*sizes[s],H('source',d,t,s),s))
            used[src]+=1
            row=bank[src].pop(0)
            queue.append(dict(**brief(row),source=src,roles=row['assignment']['roles'],domain_rank=30+t,
                              line_sha=row['line_sha'],object_sha=row['object_sha']))
        by_domain[d]=queue
    for pos in range(max(EXP_COUNTS.values())):
        for d in DOM:
            if pos<len(by_domain[d]):index.append(dict(by_domain[d][pos],rank=len(index)+1))
    return index

def expanded_plan(original,inputs,prior_segments):
    from independent_design import verify_extension
    rows=expansion_rows()
    with (XP/'provenance_private.jsonl').open('rb') as f:meta=[strict_load(line) for line in f]
    require(len(meta)==len(rows) and stat.S_IMODE((XP/'provenance_private.jsonl').stat().st_mode)==0o600,'private extension')
    sources=dict(inputs['sources']);shield=inputs['shield']
    names=defaultdict(set,{n:set(v) for n,v in shield['names'].items()})
    stems=defaultdict(set,{h:set(v) for h,v in shield['stems'].items()})
    whole=set(shield['whole_proof_sha'])
    for m,q in zip(meta,rows):
        require(all(m[k]==q[k] for k in ('id','domain','args','opens','goal','binders','decl_sha','type_hash')) and
                m['source'] in ('PutnamBench','FormalMATH'),'private extension mapping')
        sources[q['id']]=m['source']
        for value in (m['name'],m.get('alias')):
            if not value:continue
            word=''.join(value.lower().split())
            require(len(word)>=6,'short extension name')
            names[str(len(word))].add(sha(word));stems[sha(word[:6])].add(len(word))
        if m.get('solution_sha'):whole.add(m['solution_sha'])
    merged=dict(sources=sources,shield=dict(shield,names={k:sorted(v) for k,v in names.items()},
           stems={k:sorted(v) for k,v in stems.items()},whole_proof_sha=sorted(whole),
           coverage='200 targets. V4M and V4X names, aliases, label patterns and supplied whole-solution hashes. No full fragment coverage.'))
    index=append_queue(original['index'],rows,sources)
    verify_extension(index,sources)
    plan=dict(original,origin_plan=sha(original),index=index,limits=LIMITS,coverage=merged['shield']['coverage'],
              expansion=dict(prior_segments=prior_segments,inputs_sha=sha(merged),queue_sha=sha(index[120:]),
                             allocation='append by domain, quota 18 then global rank fallback',sensitivity='cohort V4M / V4X'))
    return plan,merged
