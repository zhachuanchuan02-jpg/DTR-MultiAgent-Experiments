from verifier import *
from binders import args
from collections import Counter
import itertools
POOL=ROOT/'pool/hard_pool_180.jsonl'
CACHE=ROOT/'pool/build'
AREAS=dict(alg=['Algebra','LinearAlgebra','RingTheory','FieldTheory','GroupTheory'],
           num=['NumberTheory','Data/Nat','Data/Int','Data/ZMod','Data/Rat','RingTheory/Int','RingTheory/Cyclotomic','RingTheory/DedekindDomain','RingTheory/UniqueFactorizationDomain','RingTheory/Valuation','Algebra/ContinuedFractions'],
           dis=['Combinatorics','Data/Finset','Data/Fintype','Data/List','Order','SetTheory','Computability','Data/Set','Data/Fin','Data/Multiset','Data/Vector','Data/Matrix','GroupTheory/Perm','GroupTheory/Sylow','Probability/Combinatorics'],
           fun=['Analysis','Topology','MeasureTheory'])
TACTICS='simp ring linarith nlinarith omega norm_num aesop decide positivity tauto'.split()
def sources():
    base=ENV/'mathlib'
    found={}
    for d,dirs in AREAS.items():
        for folder in dirs:
            for path in sorted((base/'Mathlib'/folder).rglob('*.lean')):
                mod='.'.join(path.relative_to(base).with_suffix('').parts)
                src=re.sub(r'/-.*?-/|--[^\n]*','',path.read_text(),flags=re.S)
                for m in re.finditer(r'^(?:@\[[^\n]+?\]\s+)?(?:protected )?(?:theorem|lemma) ([\w.\']+)\s+(.+?)(?=\n[^\s]|\Z)',src,re.M|re.S):
                    _,sep,proof=m[2].partition(':= by')
                    size=len(proof.strip())
                    if size>=1500:
                        found.setdefault((mod,m[1].split('.')[-1]),{})[m[1]]=(d,size,m[1])
    return found
if __name__=='__main__' and sys.argv[1]=='catalog':
    src=sources()
    print(Counter(next(iter(v.values()))[0] for v in src.values()),flush=True)
    write(CACHE/'names.txt','\n'.join(sorted(set(itertools.chain(*src))))+'\n')
    with (CACHE/'types.jsonl').open('w') as f:
        subprocess.run([str(ENV/'runlean'),'--run','Catalog.lean',str(CACHE/'names.txt')],stdout=f,check=True)

def history_paths():
    paths=[]
    for d in ['_ref/DTR_v3_golden/pool','_ref/DTR_v5_ds_v41_flash/pool']:
        files=sorted((ROOT/d).rglob('*.jsonl'))
        require(files,'missing historical pool')
        paths.extend(files)
    return paths+[ROOT/'_ref_v4'/f for f in ('pool/main_pool_120.jsonl','pool/probe_20.jsonl','expansion/expansion_pool.jsonl')]

def keys(q):
    return {(('name' if k=='src_name' else k),str(q[k])) for k in ('id','src_name','name','decl_sha','type_hash') if q.get(k)}

def historical():
    seen=set()
    for path in history_paths():
        for line in path.read_text().splitlines():
            row=json.loads(line)
            for item in (row,row.get('static'),row.get('check')):
                if isinstance(item,dict):seen.update(keys(item))
    return seen

def load_pool():
    rows=list(map(json.loads,POOL.read_text().splitlines()))
    seen=historical()
    require(Counter(q['domain'] for q in rows)==dict.fromkeys(DOM,45),'domain counts')
    for i,q in enumerate(rows,1):
        check_target(q)
        require(q['position']==i and q['domain']==DOM[(i-1)%4],'order')
        require(args(q['binders']) is not None and q['args']==args(q['binders']),'args')
        key=keys(q)
        require(len(key)==4 and not key&seen,'overlap')
        seen.update(key)
    return rows

def candidates():
    src=sources()
    for line in (CACHE/'types.jsonl').read_text().splitlines():
        row=json.loads(line)
        name=row['name']
        entries=src.get((row['module'],name.split('.')[-1]),{})
        matches=[v for k,v in entries.items() if ('.'+name).endswith('.'+k)]
        if len(matches)!=1:continue
        domain,size,_=matches[0]
        s=' '.join(row['type'].split())
        if len(s)>670 or re.search(r'\b(by|sorry|admit|unsafe|set_option)\b|[#`"$†⋯]|\.\.\.',s):continue
        b,g='',s
        if s.startswith('∀ '):
            level=0
            for j,c in enumerate(s):
                level+=int(c in '({[⟨')-int(c in ')}]⟩')
                if c==',' and not level:
                    tmp=s[2:j]
                    if tmp.startswith(('(','{','[')):
                        idx=itertools.count()
                        tmp=re.sub(r'\[([^:\[\]]+)\]',lambda m:f'[ins{next(idx)} : {m[1]}]',tmp)
                        if args(tmp) is not None:b,g=tmp,s[j+1:].strip()
                    break
        if len(b+' : '+g)>670:continue
        yield seal(dict(domain=domain,id='H'+sha(name)[:14],src_name=name,source=row['module'],
                        proof_chars=size,binders=b,goal=g,args=args(b),opens=''))

def witness(q):
    return ('exact @'+q['src_name']+' '+' '.join(q['args'])).strip()

def screen(w,q):
    check_target(q)
    v=w.verify(q,witness(q))
    if not v['ok']:return dict(reason='witness',error=v['error'][:200])
    results={}
    for t in TACTICS:
        z=w.verify(q,t)
        if z['ok'] or not z.get('error') or re.search(r'^(body:|safety:|statement:|bad input)|unknown tactic|unknown identifier|unapproved axioms|target type changed|untrusted placeholder|lean timeout',z.get('error',''),re.I):
            return dict(reason=t,error=z.get('error','solved')[:200])
        results[t]=z['error'][:150]
    return dict(reason='accepted',type_hash=v['proofs'][0]['type_hash'],checks=results)

def variants(q):
    # Restore notation scopes and annotations omitted by the pretty printer.
    name=q['src_name']
    g=q['goal']
    scope=''
    if name.endswith('four_functions_theorem'):
        scope='open scoped FinsetFamily'
    elif name in ('Finset.card_mul_finset_lt_two','Finset.doubling_lt_golden_ratio','cauchy_davenport_minOrder_mul'):
        scope='open scoped Pointwise'
        g=g.replace('∃ A,','∃ A : Finset G,').replace('∃ H x Z,','∃ (H : Subgroup G) (_ : Fintype H) (Z : Finset G),')
        g=g.replace('↑H * ↑Z','(H : Set G) * (Z : Set G)').replace('↑A * ↑A⁻¹','(A : Set G) * (A : Set G)⁻¹')
    elif 'smoothingFn_mul_asympBound' in name:
        g=g.replace('fun n =>','fun (n : ℕ) =>')
    elif name=='Finpartition.equitabilise_aux':
        g=g.replace('∃ Q,','∃ Q : Finpartition s,')
    else:return
    yield seal(dict(q,goal=g,opens=scope))

def cache_path(q):
    suffix='-'+sha(q['opens'])[:8] if q['opens'] else ''
    return CACHE/(q['id']+'-'+q['decl_sha'][:12]+suffix+'.json')

def build():
    seen=historical()
    groups={d:[] for d in DOM}
    for q in candidates():
        if not keys(q)&seen:groups[q['domain']].append(q)
    for g in groups.values():g.sort(key=lambda q:(-q['proof_chars'],q['id']))
    groups['dis'].extend(v for q in list(groups['dis']) for v in variants(q))
    print({d:len(g) for d,g in groups.items()},flush=True)
    selected={d:[] for d in DOM}
    with LeanPool() as lean:
        batch=[]
        def flush():
            for q,f,path in batch:
                result=f.result() if f else read(path)
                if f:put(path,result)
                if result['reason']!='accepted':continue
                q['type_hash']=result['type_hash']
                if not keys(q)&seen and len(selected[q['domain']])<45:
                    seen.update(keys(q))
                    selected[q['domain']].append(q)
            batch.clear()
        for group in itertools.zip_longest(*(groups[d] for d in ('dis','num','fun','alg'))):
            for q in group:
                if not q or len(selected[q['domain']])>=45:continue
                path=cache_path(q)
                batch.append((q,None if path.exists() else lean.submit(screen,q),path))
                if len(batch)==2:flush()
        flush()
    print({d:len(g) for d,g in selected.items()})
    require(all(len(g)==45 for g in selected.values()),'insufficient')
    rows=itertools.chain.from_iterable(zip(*(selected[d] for d in DOM)))
    write(POOL,''.join(canonical(dict(q,position=i))+'\n' for i,q in enumerate(rows,1)))
    load_pool()
if __name__=='__main__' and sys.argv[1]=='build':build()
