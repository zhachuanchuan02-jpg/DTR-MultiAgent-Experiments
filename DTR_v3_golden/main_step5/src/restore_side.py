"""No-network recovery of a previously received full round after two Lean I/O timeouts."""
from common import *
from timeout_diagnostic import LongerWait
from verifier import prepare,source
from protocol import solve_and_card,QS
import socket,fcntl,contextlib,threading,engine_checked
from concurrent.futures import Future
from unittest.mock import patch
class EndOfReceivedRound(Exception):pass
class Receipts:
    def __init__(self,slot,db):
        self.slot=slot;self.sched=selection();self.db=db;self.cancel=threading.Event();self.got=[]
    def batch(self,q,a,r,reqs):
        if [q['id'],a,r]!=self.slot[:3]:raise EndOfReceivedRound
        result=[]
        for i,req in enumerate(reqs,1):
            zs=self.db.execute("select id,answer,reqsha,response_sha from seats where p=? and arm=? and r=? and i=? and status='ok'",(q['id'],a,r,i)).fetchall()
            require(len(zs)==1,'not yet received')
            rec=zs[0];ans=json.loads(rec['answer'])
            require(rec['reqsha']==sha(req)==ans['request_sha'] and rec['response_sha']==sha(ans) and ans['valid'],'receipt changed')
            result.append(ans);self.got.append(rec['id'])
        return result
class Confirm(LongerWait):
    def verify(self,q,body,visible=None,side=None):
        if self.work==self.exhausted and side is not None:
            pr=prepare(q,body,visible,side)
            errs=[x for x in rows(LOG/'lean_exceptions.jsonl') if x['job']==self.exhausted and x['error']=='TimeoutError']
            require(len(errs)>=2 and seconds(errs[-2]['at'],errs[-1]['at'])>=900,'incomplete timeout')
            terminal=rows(LOG/'stops.jsonl')[-1]
            require(terminal['failure']=='TimeoutError' and ['protocol.py',124,'solve'] in terminal['stack'] and ['timeout_diagnostic.py',7,'recv'] in terminal['stack'],'not a double lemma timeout')
            require(terminal['utc']>=errs[-1]['at'],'unbound stop')
            append(LOG/'longtimeouts.jsonl',dict(job=self.work,at=utctime(),side=True,prepared=sha(pr),source=sha(source(pr)),reads=len(errs),seconds=900))
            self.consumed=True
            return dict(ok=False,error='Lean verification timed out after 900 seconds',seconds=900)
        if self.work==['M062','off4',3,2] and side is None:
            pr=prepare(q,body,visible)
            x=read(EV/'wall_clock_extra.json')
            require(x['job']==self.work and sha(pr)==x['prepared'] and sha(source(pr))==x['source_sha'] and x['id']==7297,'different wall-clock input')
            self.consumed=True
            return x['result']
        for retry in range(2):
            try:return super().verify(q,body,visible,side)
            except TimeoutError:
                pr=prepare(q,body,visible,side)
                append(LOG/'additional_reads.jsonl',dict(job=self.work,at=utctime(),side=bool(side),retry=retry,prepared=sha(pr)))
                if retry:
                    append(LOG/'longtimeouts.jsonl',dict(job=self.work,at=utctime(),side=bool(side),prepared=sha(pr),source=sha(source(pr)),reads=2,seconds=900))
                    return dict(ok=False,error='Lean verification timed out after 900 seconds',seconds=900)
    def submit(self,k,*args):
        if not self.proc:self.start()
        self.work=k;now=utctime();proc=self.proc.pid
        e,p,c=solve_and_card(self,*args)
        append(LOG/'lean_jobs.jsonl',dict(job=k,slot=1,pid=proc,begin=now,end=utctime(),retry=2,proof=e['verified'],lemma=bool(e['lemma'] and e['lemma']['ok']),recovery=True))
        result=Future();result.set_result((e,p,c));return result
def run():
    require(not (ROOT/'DISPATCH_STOPPED').exists() and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'stop')
    with (LOG/'dispatch.lock').open('a') as lock,contextlib.ExitStack() as stack:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        h=[stack.enter_context(patch.object(obj,k,side_effect=AssertionError('offline recovery'))) for obj,k in [(socket,'getaddrinfo'),(socket.socket,'connect'),(socket.socket,'connect_ex')]]
        d=dbopen()
        require(not d.execute("select 1 from seats where status not in ('ok','failed')").fetchone(),'still active')
        failed=rows(LOG/'lean_exceptions.jsonl');k=failed[-1]['job'];p,a,r,i=k
        require(sum(v['job']==k and v['error']=='TimeoutError' for v in failed)>=2,'no double timeout')
        dest=folder(p,a)/(str(r)+'.json')
        require(not dest.exists() and a!='prefix','unplanned verification')
        g=Receipts(k,d);plan=g.sched['allocation'][p]
        start=utctime()
        with Confirm() as w:
            w.exhausted=k
            try:engine_checked.one(QS[p],a,g,w,plan)
            except EndOfReceivedRound:pass
            require(w.consumed,'missing resource record')
        require(len(g.got)==4 and all(not hook.called for hook in h),'wire access')
        z=read(dest);require(z['sha']==sha(z['body']),'failed local barrier')
        put(EV/('verification_resume_'+str(g.got[0])+'.json'),dict(utc=utctime(),start=start,receipt_ids=g.got,original_errors=[x for x in failed if x['job']==k],
            source=fhash(Path(__file__)),transport_read_limit=900,new_paid_calls=0,network_calls=0,job=k,barrier=z['sha']),locked=True)
        d.close();signal('local barrier recovered',p,a,r,g.got)
if __name__=='__main__':run()
