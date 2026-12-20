"""Optional third pass. Same validation. Beta-reduce the two closed miniF2F lets."""
from supplement import *
def more_candidates():
 hist=bank(rows(AUDIT/'history_checked.jsonl'))
 past=bank(q for f in ['local','extra'] for q in rows(WORK/(f+'.jsonl')))
 ids=set();chosen=[]
 for q in list(rows(WORK/'source_local.jsonl'))+list(more()):
  if q['id'] in ids or collision(hist,q) or collision(past,q):continue
  ids.add(q['id'])
  if q['id']=='M099':
   assert q['goal']=='let a := (2 / Real.sqrt 3); u 0 = a ∨ u 0 = -a'
   q['goal']='u 0 = (2 / Real.sqrt 3) ∨ u 0 = -(2 / Real.sqrt 3)'
   q['syntax_port']=['beta-reduce let a']
  if q['id']=='M040':
   assert q['goal']=='letI P : ℕ → Prop := (Nat.Prime) P (a + b + ((a - b : ℕ) + (a + b)))'
   q['goal']='Nat.Prime (a + b + ((a - b : ℕ) + (a + b)))'
   q['syntax_port']=['beta-reduce letI P']
  if q['id'][0]!='M':
   if len(full(q))>216 or len(q['args'])>14:continue
   if re.search(r'(?i)padic|totient|multiplicity|cyclotomic|Polynomial|\.eval|\.coeff|IsAlgebraic|Ideal\.|isPrimitiveRoot|Euclidean|Collinear|Orthogonal|Isometry|transcendental|circle|Affine|innerProduct|quadraticform|Pell|Cayley|Weird|Frobenius|Dioph|charP|measureTheory|diffeomorph|WithTop|subgroup|\bmatrix\b|determinant|\.det\b|partition|Finsupp|Nat\.factorization|Nat\.primeFactors|\.powerset|Equiv\.Perm|ℙ|ENNReal|EReal|AEStronglyMeasurable|posRad|Nat\.radical|largestFactors|lucas|[0-9]{10,}|∫|limsup|Tendsto|Integrable|divisors',full(q)):continue
  q=upgrade(q)
  if q.get('original_opens'):q['opens']=q['original_opens']
  if not (safe(full(q)) and check_open(open_lines(q))):continue
  if collision(hist,q) or collision(past,q):continue
  q['domain']=dom(q);q['score']=score(q)
  chosen.append(q)
  register(past,q)
 return chosen
if __name__=='__main__':
 items=more_candidates()
 write_rows(WORK/'further.jsonl',items)
 print('third pass',collections.Counter(q['domain'] for q in items))
