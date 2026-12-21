from p15_sources import *
import run as R
from concurrent.futures import ThreadPoolExecutor
class Four(verifier.LeanPool):
 def __init__(self):
  super().__init__()
  self.pool.shutdown()
  self.pool=ThreadPoolExecutor(4)
 def __enter__(self):
  try:
   for i in range(4):
    w=verifier.Worker();self.workers.append(w);w.start();self.available.put(w);print('ready',i+1,flush=True)
  except BaseException:
   self.__exit__();raise
  return self
def stop(s,e):raise RuntimeError('API stopped, HTTP '+str(s))
def score(q):
 t=q['binders']+' '+q['goal']
 return len(t)+18*len(re.findall(r'∃|∀|∏|Prime|dvd|IsLeast|gcd|card|∣|log|⁻¹|factorial',t))+25*bool(re.search('imo|aime',q['name']))-10*q['name'].startswith('mathd')
def groups():
 a=[q for q in get('p15_static') if q['reason']=='ok']
 for d in DOM:
  for src in 'BA':
   g=sorted([q for q in a if q['domain']==d and q['id'][0]==src],key=lambda q:(score(q),q['id']))
   for j,q in enumerate(g):
    yield dict(q,rank=j+1,difficulty='step-easy' if src=='A' else 'basic' if j<16 else 'medium')
def select():
 a=list(groups())
 qs=[]
 for i in (1,5,9):
  for d in DOM:
   for tag in ('basic','step-easy','medium'):
    g=[q for q in a if q['domain']==d and q['difficulty']==tag]
    qs.append(assign(g[i-1],len(qs)))
 return qs
def pilot(qs,teams):
 res=list(teams.map(R.arm,qs))
 lost=[(q,x) for q,x in zip(qs,res) if not x['body']['solved']]
 chosen=[]
 for k in range(2):
  for j,d in enumerate(DOM):
   g=[p for p in lost if p[0]['domain']==d and p not in chosen]
   if g:chosen.append(min(g,key=lambda p:(p[0]['difficulty']!=('basic','medium','step-easy')[(j+k)%3],score(p[0]))))
 pin(R.out/'pairs.json',[q['id'] for q,x in chosen])
 def pair(row):
  j,(q,x)=row
  for a in (['on0','on4'] if j%2==0 else ['on4','on0']):
   R.arm(q,'primary',a,dict(queues=['primary'],slot=j+1,masks=[list(SEATS[:k]) for k in range(5)]),x)
 list(teams.map(pair,enumerate(chosen)))
def execute(folder,qs,fn):
 R.out=ROOT/folder;R.api.stop=stop
 with exclusive():
  pin(R.out/'config.json',dict(model=R.api.MODEL,params=R.params,lean=verifier.lean_version(),lean_workers=4,pool=sha(qs),protocol=fhash(ROOT/'protocol.py')))
  configure(read(ROOT/'shield.json'))
  with Four() as R.lean,ThreadPoolExecutor(12) as R.net,ThreadPoolExecutor(3) as teams:fn(qs,teams)
if __name__=='__main__':
 qs=select();save('p15_probe',qs);execute('phase15',qs,pilot)
