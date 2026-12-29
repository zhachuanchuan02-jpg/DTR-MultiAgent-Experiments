"""Checks for every release receipt, including offline-only witness proof material."""
from common import *
from verify import passed,request,proof_safe,file_digest
from static_check import static_source
import statistics

TYPE=('type_hash','type_alpha','type_shape')
TACTIC_WORDS='''abel abs_cases aesop apply assumption by_cases by_contra by_contra! calc cases change choose clear congr congr! constructor contrapose contrapose! conv conv_lhs conv_rhs decide dsimp exact exact_mod_cast exfalso ext field_simp filter_upwards fin_cases first funext generalize gcongr grind have induction infer_instance injection interval_cases intro intros linarith linear_combination linarith! nlinarith nlinarith! norm_cast norm_num norm_num1 nth_rewrite obtain omega positivity push_cast push_neg rcases refine replace revert rewrite rfl right ring ring_nf rintro rw set simp simp_all simp_rw simpa specialize split split_ifs subst suffices swap tauto trivial unfold use zify'''.split()
BAD_MESSAGE=re.compile(r'heartbeat|timeout|timed out|maximum recursion|deep recursion|interrupted|stack overflow|out of memory|internal exception|kernel exception|unknown tactic|unknown identifier|unknown constant|unexpected token|has not been imported|failed to synthesize instance of type class\s*$',re.I)
def tactics(p):
 pattern=r'(?<![.\w])('+'|'.join(map(re.escape,sorted(set(TACTIC_WORDS),key=len,reverse=True)))+r')(?![\w])'
 found=list(dict.fromkeys(re.findall(pattern,p)))
 if 'decide +kernel' in p:found.append('decide +kernel')
 assert found
 return found
def job(q,op,p=''):return sha(line([q['id'],request(q,op,p),file_digest]))
def correct(q,r,op,p=''):
 assert r['id']==q['id'] and r['ok'] and r['checker_sha']==file_digest and r['job_sha']==job(q,op,p),q['id']
 assert r['decl_sha']==q['decl_sha'] and r['op']==op and set(r['statement_axioms'])<=AX
 assert all(q[k] and r[k]==q[k] for k in TYPE)
 if op=='screen':
  assert r['pass_check'] and set(r['tests'])==set(TACTICS)
  for k,v in r['tests'].items():
   assert v['kind']=='fail' and not v['ok'] and re.fullmatch('[a-f0-9]{64}',v['error_sha']) and v['head'] and not BAD_MESSAGE.search(v['head']),(q['id'],k,v)
 elif op=='proof':
  assert r['proof_sha']==sha(p)
  if p in ['by\n  decide','by\n  decide +kernel']:
   v=r['result'];assert not r['pass_check'] and not v['ok'] and v['kind']=='fail' and v['error'] and not BAD_MESSAGE.search(v['error']),(q['id'],v)
  else:assert r['pass_check'] and passed(r,op) and proof_safe(p)
 else:assert op=='type' and r['pass_check']
def verify_B(items,receipts):
 data=static_source(items)
 assert (LEAN/'PoolStatic.lean').read_text()==data
 s=(ROOT/'logs/PoolStatic.out').read_text()
 assert 'error' not in s and 'sorry' not in s
 assert len(items)==len(receipts)==s.count('DTR_STATIC ')==416
 stamp=sha(data)
 for q,r in zip(items,receipts):
  assert r['id']==q['id'] and r['source_sha']==stamp and set(r['axioms'])<=AX and r['match']
  assert r['type_hash']==q['type_hash'] and r['decl_sha']==q['decl_sha']
  assert s.count("DTR_STATIC DtrB_"+q['id']+" "+r['type_hash']+" ["+', '.join(r['axioms'])+"]")==1
def witnesses(items,proofs):
 return [dict(id=q['id'],proof=q['proof'],source='v3_local_witness',nonempty_body_lines=q['n'],
   key_tactics=tactics(q['proof']),proof_sha256=sha(q['proof']),decl_sha=q['decl_sha'],type_hash=q['type_hash'],
   axioms=r['result']['axioms']) for q,r in zip(items,proofs)]
def pull(items):
 raw={}
 for op,storage,p,target in [('screen','rescreen','','screens'),('proof','independent_proofs',None,'proofs'),('proof','additional_checks','by\n  decide','decide'),('proof','kernel_checks','by\n  decide +kernel','decide_kernel')]:
  table={r['job_sha']:r for r in rows(WORK/(storage+'.jsonl'))}
  checks=[]
  for q in items:
   term=q['proof'] if p is None else p
   r=table[job(q,op,term)]
   correct(q,r,op,term)
   checks.append(r)
  raw[target]=checks
 b=list(rows(WORK/'PoolStatic.jsonl'))
 verify_B(items,b)
 raw['static_B']=b
 return raw
def verify_all(items,receipts,w):
 assert len(w)==416 and len({r['id'] for r in w})==416
 assert w==witnesses(items,receipts['proofs'])
 for k,checks in receipts.items():
  assert len(items)==len(checks)==416
  if k=='static_B':
   verify_B(items,checks)
   continue
  for q,r in zip(items,checks):
   op='screen' if k=='screens' else 'proof'
   term={'screens':'','proofs':q['proof'],'decide':'by\n  decide','decide_kernel':'by\n  decide +kernel'}[k]
   correct(q,r,op,term)
   assert q['proof'].startswith('by\n') and q['n']==len([s for s in q['proof'].splitlines()[1:] if s.strip()])
 return True
def rank_summary(xs):
 return dict(n=len(xs),min=min(xs),median=statistics.median(xs),p90=round(statistics.quantiles(xs,n=10,method='inclusive')[-1],4),max=max(xs))
