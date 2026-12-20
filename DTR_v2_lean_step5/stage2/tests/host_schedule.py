"""Offline scheduling adapter audit only. No API requests."""
from design import *
from unittest.mock import patch
import verifier,host_wait,desk,sys
if __name__=='__main__':
    assert __debug__
    sys.addaudithook(lambda event,args:require(not event.startswith('socket.'),'offline only'))
    cls=host_wait.Patient
    for name in ['verify','raw','static','start','close']:assert getattr(cls,name)==getattr(verifier.Worker,name)
    with patch.object(verifier.Worker,'recv',lambda s,n:n):
        assert [cls().recv(t)for t in (360,60,100)]==[1800,600,100]
    with patch.object(desk,'locked',return_value=True),patch.object(desk,'config',side_effect=AssertionError)as trap:
        try:host_wait.resume()
        except RuntimeError as e:assert 'Stage 2 closed'in str(e)
        else:raise AssertionError
        trap.assert_not_called()
    result=dict(plan=sha(pinned()),split=fhash(D/'split.json'),replay=fhash(D/'replay_lock.json'),
        sources={p:fhash(ROOT/p)for p in ['src/host_wait.py','tests/host_schedule.py','src/recover.py','src/verifier.py','src/run.py','lean_env/WorkerExact.lean']},
        before_receipts=len(list(STEP.glob('*/*/*.json'))),utc=utctime(),original_lean_methods=True,
        recv=[1800,600],proof_setting='unchanged',offline_block=True)
    assert result['before_receipts']==3052
    put(D/'host_schedule.json',result,locked=True)
    print('Host time allowances tested, pinned and closed guard checked.')
