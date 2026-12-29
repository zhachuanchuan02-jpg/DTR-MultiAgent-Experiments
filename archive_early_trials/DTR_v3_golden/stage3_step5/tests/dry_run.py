"""Deterministic local transport, real SQLite, real Lean, new audit sessions."""
import sys,os
sys.dont_write_bytecode=True
def block(event,args):
    if event.startswith('socket.'):raise RuntimeError('offline only')
sys.addaudithook(block)
from common import *
import engine,review,contextlib,transport,threading,sqlite3,tempfile
from ledger import Writer,exclusive,recorded,sqlitefile,check_live
from verifier import seal
import protocol
from collections import Counter
from unittest.mock import patch
def forbidden(*args,**kw):raise AssertionError('live transport forbidden')
transport.Live.send=transport.Live.meter=transport._load_at_runtime=forbidden
class Sim:
    delay=0;live=False
    def __init__(self,retry=True,forced=None):
        self.stop=threading.Event();self.lock=threading.Lock();self.calls=Counter();self.fail=forced
        self.m={k:0 for k in transport.COUNTS};self.retry=retry
    def meter(self):
        with self.lock:
            n=self.m['success_calls']
            return dict(self.m,currency='CNY',used=str(D(100)+n*D('.01')),summary_total='5000',utc=utctime())
    def send(self,req,slot,offset):
        p,a,r,i=slot
        with self.lock:
            self.calls[slot]+=1
            code=self.fail
            if self.retry and self.calls[slot]==1 and a=='prefix' and p=='T001' and r==1 and i<=3:code=429 if i<3 else 503
            if code is not None:
                if code not in transport.RETRY:self.stop.set()
                if code!=429:self.m['failed_calls']+=1;self.m['total_calls']+=1
                return transport.normalize(None,dict(valid=False,http=code,failure='Simulated'),req,utctime(),.01)
            proof='NONE';goal='NONE';just='NONE'
            if r in (1,3) and i==1:goal,just='n + 0 = n','simp'
            if r==1 and i==3:goal,just='False','exact True.intro'
            if r==2 and i==2:proof='exact True.intro'
            if p=='T001' and r==2 and i==1:proof=':= by rfl'
            if r==4 and i==2 and (a in ('Control','Keep') or (a in ('Random2','When') and p=='T002')or (a=='Whom' and p=='T004')):proof=':= by exact L31'
            if r==5 and i==3 and a=='Reset4' and p=='T003':proof='by rfl'
            msg='TIP\nUse reflexivity.\nNOTE\nfixture\nFACT\n'+goal+'\nJUSTIFY\n'+just+'\nPROOF\n'+proof
            u=dict(prompt_tokens=1500,cached_tokens=250,completion_tokens=100,reasoning_tokens=25,total_tokens=1600)
            self.m['total_calls']+=1;self.m['success_calls']+=1
            for k,v in zip(transport.K,transport.tokens(u)):self.m[k]+=v
            return transport.normalize(None,dict(valid=True,http=200,model='step-5',usage=u,finish='stop',content=msg),req,utctime(),.01)
def fixtures():
    return {p:seal(dict(id=p,binders='(n : ℕ)',goal='n = n',args=['n'],opens='',type_hash='3181628533',assignment={'roles':[1,2,3,4]}))
        for p in ['T001','T002','T003','T004']}
def denied(fn):
    try:fn()
    except (ValueError,RuntimeError):return
    raise AssertionError('expected refusal')
def fresh(name):
    return Path(tempfile.mkdtemp(prefix=name+'-',dir=ROOT/'offline'))
def request(q):
    return [protocol.fixed_request(q,1,i,protocol.blank(),[],[])[0]for i in S]
def fault_tests():
    q=fixtures();p='T001';req=request(q[p]);g=(p,'prefix',1,req)
    for code in (403,0):
        b=fresh('stop');io=Sim(False,code)
        with exclusive(b):
            w=Writer(b,io,q);w.start()
            try:denied(lambda:w.dispatch([g]));denied(lambda:w.dispatch([g]))
            finally:w.close()
            require((b/'DISPATCH_STOPPED').is_file() and len(io.calls)<=4,'fatal not latched')
    b=fresh('budget');io=Sim(False)
    with exclusive(b):
        w=Writer(b,io,q);w.start()
        w.high=lambda:D('799.85')
        try:denied(lambda:w.dispatch([g]))
        finally:w.close()
        require(not io.calls and (b/'DISPATCH_STOPPED').exists(),'admission limit')
    b=fresh('restore');io=Sim(False)
    with exclusive(b):
        w=Writer(b,io,q);w.start()
        one=w.dispatch([g]);w.close()
        (b/'run.sqlite').rename(b/'interrupted.sqlite')
        w=Writer(b,io,q);w.start()
        try:
            two=w.dispatch([g])
            w.finish(1,one[0][0])
            require(w.ok==4 and one==two and sum(io.calls.values())==4,'duplicate seat')
        finally:w.close()
    put(ROOT/'offline/fault_tests.json',dict(synthetic=True,restore_without_resend=True,http403=True,unknown=True,budget=True,duplicate_receipt=True,network_calls=0))
def dry():
    b=fresh('dry');q=fixtures();io=Sim()
    print('synthetic directory',b.name,flush=True)
    from lean_tests import closed,matcher_case
    owned=[];extra=[];checked=[]
    class ObservedPool(engine.Pool):
        def __enter__(self):
            value=super().__enter__();owned.extend(self.pids)
            try:
                if self.audit and extra:
                    checked.extend(self.call(lambda w,q0,c0:w.certify(q0,c0),x,y).result() for x,y in extra)
                elif not self.audit and not extra:
                    extra.extend(self.call(matcher_case).result())
            except BaseException:
                self.__exit__();raise
            return value
    with patch.object(engine,'Pool',ObservedPool):result=engine.run(b,io,q)
    closed(owned);print('Generation workers closed, tuple checks',len(extra),flush=True)
    require(result['valid']==248 and result['attempts']==251 and len(io.calls)==248,'seat cardinality')
    denied(lambda:check_live(b));denied(lambda:transport.Live(ROOT/'live'))
    print('inference replay complete',result['valid'],flush=True)
    with patch.object(review,'Pool',ObservedPool):a=review.audit(b,q,synthetic=True)
    closed(owned);require(len(checked)==4,'tuple certificates')
    require(a['status']=='SYNTHETIC_PASS' and a['eligible']==3 and a['layers']['kernel']['certified']>0,'dry audit')
    require(a['layers']['billing']['unmetered_429']==2,'gateway accounting')
    with contextlib.closing(sqlitefile(b/'run.sqlite'))as db:
        check=dict(max_concurrency=db.execute('select max(json_array_length(slots)) from batches').fetchone()[0],
                   reduced_waves=db.execute('select count(*) from batches where lanes=2').fetchone()[0])
        require(check['max_concurrency']==12 and check['reduced_waves']>0,'concurrency')
    put(ROOT/'offline/dry_result.json',dict(inputs='synthetic only',http_calls=0,credential_reads=0,folder=b.name,worker_pids=owned,reaped=True,tuple_certified=checked,**check,**a))
    print(a['status'],a['layers']['kernel'],check,flush=True)
if __name__=='__main__':
    fault_tests();print('budget, fatal, restore and idempotence PASS',flush=True)
    if '--fault-only' not in sys.argv:dry()
