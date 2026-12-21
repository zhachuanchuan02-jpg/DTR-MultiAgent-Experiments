from p15_run import *
POOL='candidate_pool_v2_72'
CFG=ROOT/'phase2_72.json'
def slots():
 for n in range(72):
  d=DOM[n//18];i=n%18
  pair=PAIRS[i%6];a,b=map(int,pair);c,e=sorted(set(SEATS)-{a,b})
  order=[a,b,c,e] if (n//18+i//6)%2==0 else [b,a,e,c]
  yield dict(domain=d,slot=n+1,pair=pair,masks=[order[:k] for k in range(5)],
   repeat=i in (6,8,10) if n//18%2==0 else i in (7,9,11),
   queues={b:sorted(ARMS,key=lambda a:sha(['ds72',n,b,a])) for b in ('primary','repeat')})
def config(qs):
 return dict(pool=sha(qs),model=R.api.MODEL,params=R.params,entry=dict.fromkeys(DOM,18),repeat=dict.fromkeys(DOM,3),lean_workers=4,slots=list(slots()),code={p:fhash(ROOT/p) for p in ['phase2_72.py','p15_run.py','run.py','api_probe.py','protocol.py','verifier.py','lean_env/WorkerExact.lean','shield.json']})
def main(qs,teams):
 chosen=[]
 for d in DOM:
  group=[q for q in qs if q['domain']==d];eligible=[]
  for i in range(0,len(group),3):
   if len(eligible)>=18:break
   batch=group[i:i+3]
   eligible.extend((q,x) for q,x in zip(batch,teams.map(R.arm,batch)) if not x['body']['solved'])
  require(len(eligible)>=18,'insufficient eligible '+d)
  chosen+=eligible[:18]
 plan=list(zip(chosen,slots()))
 pin(R.out/'plan.json',[dict(id=q['id'],origin=x['sha'],**s) for (q,x),s in plan])
 for b in ('primary','repeat'):
  def process_slot(row):
   (q,x),s=row
   for a in s['queues'][b]:R.arm(q,b,a,s,x)
  list(teams.map(process_slot,[row for row in plan if b=='primary' or row[1]['repeat']]))
def validate(qs):
 require(config(qs)==read(CFG),'config drift')
 require(len(qs)==len({q['type_hash'] for q in qs})==len({q['decl_sha'] for q in qs})==160,'duplicates')
 for field in ('type_hash','decl_sha','id'):
  require(not {q[field] for q in qs}&{q[field] for n in ('p15_probe','probe','cal') for q in get(n)},'pilot overlap '+field)
 for d in DOM:
  g=[s for s in slots() if s['domain']==d]
  require(len(g)==18 and sum(s['repeat'] for s in g)==3 and sum(q['domain']==d for q in qs)==40,'quota')
 configure(read(ROOT/'shield.json'))
 for q in qs:
  require(q['reason']=='ok' and q['static']['ok'] and q['static']['type_hash']==q['type_hash'],'static')
  check_target(q)
  priv,c,board,o,clear=start(q,'prefix','prefix',None,None)
  for i in SEATS:request(q,'prefix','prefix',1,i,priv,c,board,o,clear,o,None)
 print('validated 160, 72+12, 840 arms')
if __name__=='__main__':
 qs=get(POOL);validate(qs)
 if sys.argv[1:]==['--start']:execute('main72',qs,main)
