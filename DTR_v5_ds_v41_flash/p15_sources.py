from build_pool import *
import static_check,verifier
static_check.ENV=ROOT/'phase15_env'
def domain(t):
 if re.search(r'∑|∏|Finset|\.card|Nat\.(choose|factorial)|Set\.|ℕ →|List|Fintype|Multiset|Sequence',t):return 'dis'
 if re.search(r'Real\.|→|Polynomial|Complex\.|ℂ|√|⌊|⌈|Function\.',t):return 'fun'
 if re.search(r'ℕ|ℤ|Nat\.|Int\.|%|∣|ModEq|Prime|gcd|lcm',t) or not re.search('[a-zA-Zℝ]',t):return 'num'
 return 'alg'
def sources():
 for f in ('stage2_pool','stage3_heldout'):
  for j,q in enumerate(map(json.loads,open(ROOT.parent/('DTR_v3_golden/pool/'+f+'.jsonl')))):
   yield dict(id='A'+q['id'],source=q['source'],origin=f,name=q['src_name'],original_hash=q['type_hash'],**{k:q[k] for k in ('domain','binders','goal','opens')})
 for f in sorted(Path('raw_tmp').glob('*/MiniF2F/[VT]*lean')):
  t=re.sub(r'/-.*?-/|--[^\n]*','',f.read_text(),flags=re.S)
  for i,x in enumerate(re.split('^theorem ',t,flags=re.M)[1:]):
   name,s=' '.join(re.split(r':=\s*(?:by\b|rfl\b)',x)[0].split()).split(' ',1)
   s=re.sub(r'\banswer\s*\(','(',s)
   depth=0
   for j,c in enumerate(s):
    if not depth and c==':':break
    depth+=int(c in '({[')-int(c in ')}]')
   assert s[j]==':',name
   yield dict(id=f'B{f.stem[0]}{i:03}',source='miniF2F-'+f.stem,origin=f.stem,name=name,domain=domain(s),binders=s[:j].strip(),goal=s[j+1:].strip(),opens='open scoped Real Nat Topology Polynomial')
def get(n):return list(map(json.loads,open(ROOT/'pool'/(n+'.jsonl'))))
def save(n,l):write(ROOT/'pool'/(n+'.jsonl'),''.join(canonical(x)+'\n' for x in l))
if __name__=='__main__':
 print(verifier.lean_version(),flush=True)
 configure(read(ROOT/'shield.json'))
 old={q['type_hash'] for n in ('probe','cal') for q in get(n)}
 seen=set();names=set();audit=[]
 with Worker() as w:
  for q in sources():
   q=seal(dict(q,args=args(q['binders'])))
   x=w.static(q);h=x.get('type_hash');reason='ok'
   if not x['ok'] or q.get('original_hash',h)!=h:reason='static'
   elif '.variants.' in q['name']:reason='variant'
   elif h in old:reason='phase1'
   elif h in seen or q['name'] in names and q['source'].startswith('mini'):reason='duplicate'
   elif q['args'] is None or suspicious(declaration(q)):reason='protocol'
   else:
    seen.add(h);names.add(q['name'])
   audit.append(dict(q,static=x,type_hash=h,reason=reason))
   if len(audit)%100==0:print(len(audit),collections.Counter(a['reason'] for a in audit),flush=True)
 save('p15_static',audit)
