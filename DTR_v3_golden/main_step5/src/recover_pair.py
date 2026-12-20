"""Resolve the two independent local issues that finished in the same executor shutdown."""
from restore_side import *
import verify_tuples
cases=[['M099','rep_on0',5,1],['M042','rep_on0',4,1]]
class Challenge(Confirm):
    def verify(self,q,body,visible=None,side=None):
        t=utctime()
        try:
            r=verify_tuples.Worker.verify(self,q,body,visible,side)
        except TimeoutError:
            require(self.work==cases[1] and side is not None,'unexpected timeout')
            errs=[x for x in rows(LOG/'lean_exceptions.jsonl') if x['job']==self.work and x['error']=='TimeoutError']
            require(len(errs)>=2 and seconds(errs[-2]['at'],errs[-1]['at'])>=900 and seconds(t,utctime())>=899,'short deadline')
            pr=prepare(q,body,visible,side)
            append(LOG/'longtimeouts.jsonl',dict(job=self.work,at=utctime(),side=True,prepared=sha(pr),source=sha(source(pr)),reads=len(errs)+1,seconds=900))
            r=dict(ok=False,error='Lean verification timed out after 900 seconds',seconds=900)
        if self.work==cases[0] and side is None:
            m=read(EV/'matcher_second.json')
            require(r['ok'] and r['proofs'][-1]['type_hash']==m['raw'] and r['local_check']['locked']==m['expected'] and r['decl_sha']==m['decl'],'cross-check failed')
        append(LOG/'challenges.jsonl',dict(job=self.work,begin=t,side=bool(side),end=utctime(),pid=self.proc.pid if self.proc else None,ok=r.get('ok'),error=(r.get('error') or '')[:120]))
        return r
def process(k):
    require(not (ROOT/'DISPATCH_STOPPED').exists() and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'stop')
    with (LOG/'dispatch.lock').open('a') as lock,contextlib.ExitStack() as stack:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        h=[stack.enter_context(patch.object(obj,key,side_effect=AssertionError('offline recovery'))) for obj,key in [(socket,'getaddrinfo'),(socket.socket,'connect'),(socket.socket,'connect_ex')]]
        d=dbopen()
        require(not d.execute("select 1 from seats where status not in ('ok','failed')").fetchone(),'still active')
        p,a,r,i=k;dest=folder(p,a)/(str(r)+'.json')
        require(k in cases and not dest.exists(),'unplanned verification')
        st=rows(LOG/'stops.jsonl')[-1]
        require(st['problem']=='unexplained type drift' and ['verifier_both.py',119,'verify'] in st['stack'],'incorrect termination')
        failed=[x for x in rows(LOG/'lean_exceptions.jsonl') if x['job']==k]
        if k==cases[0]:failed.append(st)
        g=Receipts(k,d);plan=g.sched['allocation'][p];start=utctime()
        with Challenge() as w:
            try:engine_checked.one(QS[p],a,g,w,plan)
            except EndOfReceivedRound:pass
        require(len(g.got)==4 and g.got[0]==(21515 if k==cases[0] else 21475) and all(not hook.called for hook in h),'wire or receipt mismatch')
        z=read(dest);require(z['sha']==sha(z['body']),'failed local barrier')
        put(EV/('verification_resume_'+str(g.got[0])+'.json'),dict(utc=utctime(),start=start,receipt_ids=g.got,original_errors=failed,
            source=fhash(Path(__file__)),verifier=fhash(Path(verify_tuples.__file__)),transport_read_limit=900,new_paid_calls=0,network_calls=0,job=k,barrier=z['sha']),locked=True)
        d.close();signal('local barrier recovered',p,a,r,g.got)
if __name__=='__main__':
    import sys
    process(cases[int(sys.argv[1])])
