from proofs import *
def proved(check_all=True):
 a={q["id"]:q for prefix in ("local","extra","further","workbook","test") if (WORK/(prefix+"_passed.jsonl")).exists() for q in rows(WORK/(prefix+"_passed.jsonl"))}
 ws=read_proofs();rs={r['job_sha']:r for r in rows(WORK/'witness.jsonl')}
 b=bank(rows(AUDIT/'history_checked.jsonl'));got={}
 for j,(p,i) in ws.items():
  q=a[j];r=rs.get(digest(q,p),{})
  assert len(i)==1 and i[0] in DOMAINS,(j,i)
  if not r.get('pass_check'):continue
  assert q['type_hash']==r['type_hash'] and q['decl_sha']==r['decl_sha']
  if collision(b,q):
   if check_all: print('COLLISION',j,collision(b,q),[k for k,t in got.items() if collision(bank([t]),q)])
   continue
  register(b,q);got[j]=dict(q,domain=i[0],n=p.count('\n'),proof=p)
 return got
if __name__=='__main__':
 a=proved()
 for d in DOMAINS:
  xs=[q for q in a.values() if q['domain']==d]
  print(d,len(xs),'1-2 / 3 / 4-15 / 16-20 / 21-30 / 31-45 / >45',*[sum(l<=q['n']<=h for q in xs) for l,h in [(1,2),(3,3),(4,15),(16,20),(21,30),(31,45),(46,1000)]])
  print(' '.join(q['id'] for q in xs if q['source'].startswith('mini')))
 print(len(a))
 if len(sys.argv)>1:
  for q in sorted(a.values(),key=lambda q:(q['n'],q['id'])):
   if q['domain'] in sys.argv[1] and int(sys.argv[2])<=q['n']<=int(sys.argv[3]):print(q['n'],show(q)[:int(sys.argv[4])])
