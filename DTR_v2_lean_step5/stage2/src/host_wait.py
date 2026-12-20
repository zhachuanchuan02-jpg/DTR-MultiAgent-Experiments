"""Host scheduling only: allow a slow Mathlib load, drop idle Lean before a checkpoint.
The locked worker, proof jobs, dispatch, verification limits and checkpoint implementation
are used unchanged. This file does not read model credentials.
"""
import sys,time
from contextlib import ExitStack
from unittest.mock import patch
import recover,run,desk,verifier
from design import *
PIN=D/'host_schedule.json'
class Patient(verifier.Worker):
    active=None
    def __enter__(self):
        assert Patient.active is None
        try:
            v=super().__enter__()
        except BaseException:
            self.close()
            raise
        Patient.active=self
        return v
    def __exit__(self,*args):
        Patient.active=None
        return super().__exit__(*args)
    def recv(self,seconds):
        duration={360:1800,60:600}.get(seconds,seconds)
        start=time.monotonic()
        try:return super().recv(duration)
        finally:
            dt=time.monotonic()-start
            if dt>seconds:print('Extended local Lean wait (s)',seconds,round(dt,2),utctime(),flush=True)
def resume():
    desk.boundary()
    assert __debug__ and sys.argv[1:]==['suffix']
    cred=read(PIN)
    assert cred['plan']==sha(pinned()) and cred['split']==fhash(D/'split.json') and cred['replay']==fhash(D/'replay_lock.json')
    assert all(fhash(ROOT/k)==h for k,h in cred['sources'].items())
    check=run.gate_checkpoint
    def release_and_check(n,g):
        if not (ROOT/'checks'/f'checkpoint_{n:02d}.json').exists():
            Patient.active.close()
        return check(n,g)
    with patch.object(run,'Worker',Patient),patch.object(run,'gate_checkpoint',release_and_check):
        recover.resume()
if __name__=='__main__':
    resume()
