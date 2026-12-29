from common import *
import ledger,ledger_checked,protocol,echo_guard,copy
q=ledger.QS['M043'];a='on3';x=read(folder('M043',a)/'3.json')['body']
b=read(DATA/'frozen/M043.json')['body']['board'];req=protocol.fixed_request(q,4,1,x['priv'][0],b,x['board'][1:],ledger.OPTIONS)[0]
db=dbopen()
try:ledger.reserve(q,4,1,req)
except ValueError as e:require(str(e)=='payload statement','unexpected')
else:raise RuntimeError('expected rejection')
echo_guard.check(q,a,4,1,req,db,False)
def reject(a,r,i,msg):
 try:ledger_checked.reserve(q,r,i,msg,False,a,db)
 except ValueError:return 1
 raise RuntimeError('invalid approved')
neg=0
for arm,r,i in [('off3',4,1),('on3',4,2),('on3',5,1),('on3',3,1),('rep_on3',4,1)]:neg+=reject(arm,r,i,req)
for marker in ('Target','theorem DtrGoal ','Last own attempt','Private Lean feedback'):
 z=copy.deepcopy(req);z['messages'][1]['content']=z['messages'][1]['content'].replace(marker,marker+' changed',1);neg+=reject(a,4,1,z)
z=copy.deepcopy(req);z['messages'][1]['content']+='theorem DtrGoal bad';neg+=reject(a,4,1,z)
names=['src/echo_guard.py','src/ledger_checked.py','src/engine_checked.py','src/resume_checked.py','evidence/echo_code.diff','src/reconcile.py','src/echo_tests.py']
if not (EV/'echo_amendment.json').exists():
 require(not db.execute("select 1 from seats where status not in ('failed','ok')").fetchone(),'unresolved')
 ev=dict(utc=utctime(),after_id=db.execute('select max(id) from seats').fetchone()[0],plan=fhash(DATA/'plan.json'),selection=fhash(DATA/'selection.json'),
  cause='M043 on3 R4 seat 1 quoted its own exact target in previous answer. Only identical same-seat prior output qualifies, after full reconstruction.',
  changed_payloads=0,changed_masks=0,changed_pricing=0,positive=1,negative=neg,approved_request_sha=sha(req),files={k:fhash(ROOT/k) for k in names})
 put(EV/'echo_amendment.json',ev,locked=True)
 f=EV/'echo_amendment.sha256';f.write_text(fhash(EV/'echo_amendment.json')+'  echo_amendment.json\n');f.chmod(0o400)
import engine_checked
if not ledger.STOP.exists():engine_checked.validate()
print('pass',neg,read(EV/'echo_amendment.json')['after_id'],fhash(EV/'echo_amendment.json'))
