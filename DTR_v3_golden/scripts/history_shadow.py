"""Optional fallback exclusion signatures for four ill-formed historical log entries.
These four comparators are conservatively inferred variants, never source Type claims.
No change to a source file or to the original 647 exclusions.
"""
from verify import *
def shadow():
 previous={q['id']:q for q in rows(AUDIT/'history_checked.jsonl')}
 rec={r['id'] for r in rows(AUDIT/'history_recovered.jsonl')}
 missing={j for j,q in previous.items() if not q.get('type_hash') and j not in rec}
 assert missing=={'F1521','F2537','F2823','M162'}
 for j in sorted(missing):
  q=previous[j];s=full(q);op=q.get('original_opens','')
  if j=='F1521':s='(p q : ℝ) '+s;label='add missing real coordinates p,q'
  if j=='F2537':s='(x : ℝ) '+s;label='add missing real x'
  if j=='F2823':
   op='open Real Polynomial'
   s=q['binders']+' : (X^2 - 2*X*C (cos α) + 1 : ℝ[X]) ∣ (X^n * C (sin α) - X*C (sin (n*α)) + C (sin ((n-1)*α)))'
   label='hypothetical real polynomial with explicit coefficients'
  if j=='M162':
   s=s.replace('Real.nthRoot 3 (-8)','(-2 : ℝ)')
   label='use the value of the real cube root in place of absent external definition'
  assert s!=full(q)
  yield stamp(dict(id=j,opens=op,reason=label,mode='comparison_only',parent_decl_sha=q['decl_sha'],**parse_statement(s)))
def check(run=True):
 qs=list(shadow());path=WORK/'shadow.jsonl'
 if run:execute([(q,'type','') for q in qs],path,1)
 results={r['job_sha']:r for r in rows(path)}
 data=[]
 for q in qs:
  r=results[sha(line([q['id'],request(q,'type'),file_digest]))]
  assert r['pass_check'],(q['id'],r.get('error','')[:300])
  data.append(dict(q,**{k:r[k] for k in ['type_hash','type_alpha','type_shape','job_sha','checker_sha','statement_axioms']}))
 b=bank(data)
 for q in rows(WORK/'selected.jsonl'):assert not collision(b,q),q['id']
 f=AUDIT/'history_comparators.jsonl'
 if run:write_rows(f,data)
 else:assert data==list(rows(f))
 print('supplemental exclusions',len(data),'collisions 0')
 return data
if __name__=='__main__':check()
