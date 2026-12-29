"""Deterministic split, set before any paid outcomes. No response data are inputs."""
from common import *
from near import near
SEED='DTR-v3-offline-locked-01'
CORE='F2343 F0123 F1120 F0314 F2523 F0109 F5356 F0275 M099 F1301'.split()
BACKUP='F0736 F1374 F1128 F2178 F0942 F3043'.split()
PROBE=CORE+BACKUP
SPLITS={'probe':16,'stage2_pool':320,'stage3_heldout':80}
SOLVER=ROOT/'solver'
NAMES={'probe10':('probe',slice(0,10)),'probe6':('probe',slice(10,16)),
       'stage2_pool':('stage2_pool',slice(None)),'stage3_heldout':('stage3_heldout',slice(None))}
TIER=['B','B+','B++','C']
def bucket(n):
 assert 3<=n<=45
 return 'B' if n<=5 else 'B+' if n<=20 else 'B++' if n<=26 else 'C'
def order_key(label,j):return sha('|'.join([SEED,label,j]))
def split(items):
 q={x['id']:x for x in items}
 assert len(q)==416 and len(PROBE)==len(set(PROBE))==16
 assert all(6<=q[j]['n']<=15 for j in PROBE)
 assert collections.Counter(q[j]['domain'] for j in PROBE)==dict.fromkeys(DOMAINS,4)
 assert collections.Counter(q[j]['domain'] for j in CORE)==dict(zip(DOMAINS,[3,3,2,2]))
 # Bind the closest *different* targets to the same stage. Probe is fixed.
 close=sorted({tuple(sorted((e['id'],e['other']))) for e in near([q[j] for j in sorted(q)],[])
               if max(e['align'],e['dice'])>=.80})
 locked={j for pair in close for j in pair}
 assert locked.isdisjoint(PROBE),sorted(locked&set(PROBE))
 a={d:[] for d in DOMAINS};b={d:[] for d in DOMAINS}
 for d in DOMAINS:
  ids=[j for j in sorted(q) if j not in PROBE and q[j]['domain']==d]
  assert len(ids)==100
  groups={t:[j for j in ids if bucket(q[j]['n'])==t] for t in TIER}
  count={t:len(g)//5 for t,g in groups.items()}
  # Allocate the remainder to the largest fractional parts, with deterministic ties.
  for t in sorted(TIER,key=lambda t:(-(len(groups[t])%5),TIER.index(t)))[:20-sum(count.values())]:
   count[t]+=1
  for t,g in groups.items():
   pool=sorted(set(g)-locked,key=lambda j:order_key('holdout',j))
   assert count[t]<=len(pool)
   b[d].extend(pool[:count[t]])
  # Reserve the nearest fifth of the remaining miniF2F cases per field.
  # A same-tier exchange preserves the difficulty quotas as well as the field quotas.
  mini={j for j in ids if q[j]['source']=='miniF2F-Valid'}
  want=(len(mini)+2)//5
  while len(mini&set(b[d]))!=want:
   up=len(mini&set(b[d]))<want
   incoming=[j for j in ids if (j in mini)==up and j not in locked and j not in b[d]]
   swaps=[(order_key('source-balance',i+'|'+j),i,j) for i in incoming for j in b[d]
          if (j in mini)!=up and bucket(q[i]['n'])==bucket(q[j]['n'])]
   _,i,j=min(swaps)
   b[d].remove(j);b[d].append(i)
  a[d]=list(set(ids)-set(b[d]))
  a[d].sort(key=lambda j:order_key('stage2',j))
  b[d].sort(key=lambda j:order_key('stage3',j))
  assert len(a[d])==80 and len(b[d])==20
 def weave(x):
  return [x[d][i] for i in range(len(x['alg'])) for d in DOMAINS]
 groups={'probe':PROBE,'stage2_pool':weave(a),'stage3_heldout':weave(b)}
 assert sum(map(len,groups.values()))==len(set().union(*groups.values()))==416
 assert locked<=set(groups['stage2_pool'])
 return groups,close
def bare(q):
 return {'binders':q['binders'],'goal':q['goal'],'opens':open_lines(q)}
def metadata(q,rec,sp,i,rank):
 x={k:q[k] for k in ('id','source','subset','src_name','domain','raw_sha','decl_sha','type_hash','alpha_sha','skeleton_sha','type_alpha','type_shape')}
 x.update(split=sp,position=i,domain_rank=rank,probe_role=('primary' if i<=10 else 'reserve') if sp=='probe' else '',
   domain_zh=LABEL[q['domain']],difficulty=bucket(q['n']),witness_lines=q['n'],source_key=rec['source_key'],source_url=rec['url'],
   bare_sha256=sha(line(bare(q))),**bare(q))
 return x
def tables(items,prov):
 q={x['id']:x for x in items};src={r['id']:r for r in prov}
 groups,close=split(items)
 output={}
 for sp,js in groups.items():
  rank=collections.Counter();data=[]
  for i,j in enumerate(js,1):
   d=q[j]['domain'];rank[d]+=1
   data.append(metadata(q[j],src[j],sp,i,rank[d]))
  assert rank==dict.fromkeys(DOMAINS,SPLITS[sp]//4)
  output[sp]=data
 return output,close
def emit(items,prov):
 if (POOL/'lock.json').exists():raise FileExistsError('Cohort already locked')
 out,pairs=tables(items,prov); SOLVER.mkdir(exist_ok=True);POOL.mkdir(exist_ok=True)
 for sp,rows_ in out.items():write_rows(POOL/(sp+'.jsonl'),rows_)
 for name,(sp,sl) in NAMES.items():
  write_rows(SOLVER/(name+'.jsonl'),map(bare,out[sp][sl]))
 fields='id split position domain_rank probe_role domain domain_zh difficulty witness_lines source subset src_name source_key source_url opens binders goal raw_sha decl_sha type_hash alpha_sha skeleton_sha type_alpha type_shape bare_sha256'.split()
 write_csv(POOL/'manifest.csv',[r for sp in SPLITS for r in out[sp]],fields)
 files={str(f.relative_to(ROOT)):file_sha(f) for f in [POOL/'manifest.csv']+[POOL/(sp+'.jsonl') for sp in SPLITS]+[SOLVER/(sp+'.jsonl') for sp in NAMES]}
 dump(POOL/'lock.json',dict(version='DTR v3 offline local 1',seed=SEED,counts=SPLITS,order='file order, one-based',probe10=CORE,probe6=BACKUP,
    similar_pairs_in_stage2=pairs,sha256=files,group_ids={s:[x['id'] for x in rows_] for s,rows_ in out.items()},status='AWAITING_HUMAN_REVIEW',allow_paid=False))
 return out
if __name__=='__main__':
 from review import eligible
 qs=eligible()
 groups,pairs=split(list(qs.values()))
 print('cohorts',[(k,len(v)) for k,v in groups.items()],len(pairs),'similar pairs')
