from verifier import *
from concurrent.futures import ThreadPoolExecutor
from queue import Queue
import threading
from protocol import solve_and_card
class Pool:
    def __init__(self,n=2):self.n=n;self.workers=Queue();self.lock=threading.Lock()
    def open_one(self,i):
        from timeout_diagnostic import LongerWait
        from verifier_both import Worker as MatcherWorker
        class ConfirmedWorker(LongerWait):
            verify=MatcherWorker.verify
        w=ConfirmedWorker()
        try:
            w.start()
            with self.lock:append(LOG/'workers.jsonl',dict(slot=i,pid=w.proc.pid,ready=utctime()))
            self.workers.put((i,w))
        except BaseException:
            w.close();raise
    def __enter__(self):
        self.threads=ThreadPoolExecutor(max_workers=self.n)
        try:list(self.threads.map(self.open_one,range(1,self.n+1)))
        except BaseException:self.__exit__();raise
        return self
    def __exit__(self,*_):
        self.threads.shutdown()
        while not self.workers.empty():self.workers.get()[1].close()
    def submit(self,job,*args):return self.threads.submit(self.verify,job,*args)
    def verify(self,job,*args):
        slot,w=self.workers.get()
        try:
            for retry in range(2):
                try:
                    if not w.proc:w.start()
                    pid=w.proc.pid;when=utctime()
                    e,new,c=solve_and_card(w,*args)
                    with self.lock:append(LOG/'lean_jobs.jsonl',dict(job=job,slot=slot,pid=pid,begin=when,end=utctime(),retry=retry,proof=e['verified'],lemma=bool(e['lemma'] and e['lemma']['ok'])))
                    return e,new,c
                except (TimeoutError,RuntimeError,BrokenPipeError) as exc:
                    w.close()
                    with self.lock:append(LOG/'lean_exceptions.jsonl',dict(job=job,slot=slot,at=utctime(),error=type(exc).__name__))
                    if retry:raise
        finally:self.workers.put((slot,w))
