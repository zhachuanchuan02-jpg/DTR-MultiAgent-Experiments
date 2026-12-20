from common import *
OPENSET=set('Real Set Nat Finset BigOperators Topology Filter TopologicalSpace Polynomial Function Classical Metric Complex Int Rat NNReal ENNReal Interval MeasureTheory Matrix EuclideanSpace ComplexConjugate Ring'.split())
def check_open(s):
 return all(re.fullmatch('open (?:scoped )?[A-Za-z]+(?: [A-Za-z]+)*',r) and set(r.split())<=OPENSET|{'open','scoped'} for r in s.splitlines())
def dom(q):
 s=full(q)
 if re.search(r'\.choose|\bchoose\b|\.factorial|\bfactorial\b|[0-9nkm]!|∑|∏|Fintype|Finset|\.card|\.encard|\bFin\b|Equiv\.Perm|↪|\bℕ\s*→|\bList\b|Multiset|\bSet |\.powerset',s) and not re.search(r'IsGreatest|IsLeast|filter|∫|Tendsto|\.divisors|properDivisors|\bReal.log\b',s):return 'dis'
 if re.search(r'\b(?:logb?|cos|sin|tan|exp|arcsin|arccos|arctan|rpow|deriv|StrictMono|Monotone|Tendsto|Continuous|Differentiable|Integrable|sqrt|abs|floor|ceil|limsup)\b|Surjective|Injective|Bijective|∫|IsGreatest.*ℝ|IsLeast.*ℝ|[ℝℚ]\s*→\s*[ℝℚ]|⌊|⌈|\|[^|]+\|',s) and not re.search('∣|Nat\.sqrt|Nat\.floor|Nat\.ceil|Nat\.Prime',s):return 'fun'
 if re.search(r'\.?(?:Prime|gcd|Coprime|lcm|ModEq)|∣|%|ZMod|\.Prime|Odd |Even |Coprime|\.gcd|\.lcm|\.divisors|properDivisors|IsSquare|MOD|ZMOD',s) or 'numbertheory' in q['src_name'] or ('ℕ' in s or 'ℤ' in s) and not re.search('ℝ|ℚ|ℂ|Complex',s) and re.search(r'\^|∃|/|: ℕ\)|: ℤ\)',s):return 'num'
 if re.search(r'∑|∏|ℕ\s*→|\.card|\bSet\b|Finset',s):return 'dis'
 return 'alg'
def rejection(q):
 s=full(q)
 if not safe(s) or not check_open(open_lines(q)) or len(q['args'])>16 or len(s)>280 or len(s)<12:return 'syntax-size'
 if re.search(r'(?i)padic|totient|multiplicity|cyclotomic|\bPolynomial\b|\.eval|\.coeff|IsAlgebraic|Ideal\.|isPrimitiveRoot|Euclidean|Collinear|Orthogonal|Isometry|Irrational|transcendental|circle|Affine|innerProduct|quadraticform|Pell|Cayley|Weird|Frobenius|Dioph|charP|measureTheory|diffeomorph|WithTop|subgroup|\bmatrix\b|determinant|\.det\b|partition|Finsupp|Nat\.factorization|Nat\.primeFactors|Nat\.minFac|\.powerset|Equiv\.Perm|ℙ|ENNReal|EReal|AEStronglyMeasurable|posRad|Nat\.radical|largestFactors|lucas|[0-9]{6,}|∃.*∃.*∃|∀.*∀.*∀.*∀',s):return 'specialized'
 if re.search(r'\b(Finset|Set)\b',s) and (len(s)>204 or len(re.findall(r'∑|∏|Finset|\.card|filter',s))>5):return 'burdensome-set'
 if re.search(r'\b(?:deriv|Differentiable|Continuous|HasDerivAt|Tendsto|Integrable|limsup)\b|∫',s) and len(s)>135:return 'advanced'
 if len(re.findall(r'\^',s))>10 or len(re.findall(r'∑|∏',s))>3 or re.search(r'\^\s*[0-9]{4,}',s):return 'high-degree'
 return ''
def score(q):
 s=full(q)
 v=abs(len(s)-85)/20+max(0,len(s)-115)/18+len(re.findall(r'∀|∃|↔|↦|∧|∨',s))*.5
 v+=len(re.findall(r'Finset|Nat\.Prime|divisors|gcd|choose|\bPrime|IsLeast|IsGreatest|∫|Tendsto|deriv|Differentiable|IsLUB|IsGLB|\.card|ℂ|\^\s*\(?[a-z]+\b',s))*.7
 v+=len(re.findall(r'\d{3,}',s))*.5
 v+={'aime':1.2,'olympid':1.4,'hardmath':1.4,'blue_prove':1.1,'omni':0,'blue_quant':0.5}.get(q.get('subset',''),0)
 if q['id'][0] in 'MT':v-=3
 return round(v,4)
def get(sel):
 hist=bank(rows(AUDIT/'history_all.jsonl'));seen=bank([]);reasons=collections.Counter()
 chosen=[]
 for q in sel:
  if q.get('original_opens'):
   opens=q['original_opens']
   if check_open(opens):q['opens']=opens
   else:
    reasons['opens']+=1;continue
  if collision(hist,q):reasons['history']+=1;continue
  r=rejection(q)
  if r:reasons[r]+=1;continue
  q['domain']=dom(q);q['score']=score(q)
  chosen.append(q)
 chosen.sort(key=lambda q:(q['score'],q['id']))
 res=[]
 for q in chosen:
  if collision(seen,q):reasons['duplicate']+=1;continue
  register(seen,q);res.append(q)
 print('out',dict(reasons),'in',collections.Counter(x['domain'] for x in res))
 return res
if __name__=='__main__':
 items=get(rows(WORK/'source_local.jsonl'))
 write_rows(WORK/'local.jsonl',items)
 for d in DOMAINS:
  (WORK/(d+'.txt')).write_text('\n'.join(show(q) for q in items if q['domain']==d)+'\n')
