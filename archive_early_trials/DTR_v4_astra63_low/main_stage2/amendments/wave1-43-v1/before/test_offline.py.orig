"""Offline acceptance. Install a deny-by-default process gate BEFORE engine imports."""
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
os.umask(0o077)
os.environ['TMPDIR'] = str(HERE / 'lean_env/tmp')
os.environ['HOME'] = str(HERE / 'lean_env/home')
os.environ['DTR_OFFLINE_TEST'] = '1'
DENIED = []

def offline_boundary(event, args):
    if event in ('os.system', 'os.posix_spawn', 'os.exec', 'socket.connect', 'socket.getaddrinfo'):
        raise PermissionError('offline boundary')
    if event == 'subprocess.Popen':
        exe, argv = args[:2]
        if str(exe) == str(HERE / 'lean_env/runlean') and list(argv[1:]) in (['--version'], ['--run','WorkerExact.lean']):
            return
        DENIED.append('blocked')
        raise PermissionError('offline tests allow only the pinned Lean wrapper')

sys.addaudithook(offline_boundary)

def check_boundary():
    try:
        offline_boundary('subprocess.Popen', ('forbidden', ['forbidden']))
    except PermissionError:
        pass
    else:
        raise AssertionError('process gate failed open')
    assert DENIED == ['blocked']
    DENIED.clear()

if __name__ == '__main__':
    check_boundary()
    import unittest,subprocess
    workers=[]
    class CheckedProcess(subprocess.Popen):
        def __init__(self,cmd,*args,**kwargs):
            super().__init__(cmd,*args,**kwargs)
            if list(cmd[1:])==['--run','WorkerExact.lean']:workers.append(self)
    subprocess.Popen=CheckedProcess
    suite = unittest.defaultTestLoader.discover(str(HERE / 'tests'), pattern='check_*.py')
    if not suite.countTestCases():
        raise SystemExit('empty suite')
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    remaining=[proc for proc in workers if proc.poll() is None]
    for proc in remaining:
        proc.kill();proc.wait()
    if remaining:raise SystemExit('unclosed Lean workers')
    print('Lean workers reaped',len(workers),'remaining',len(remaining),flush=True)
    if not result.wasSuccessful() or DENIED:
        from common import Store,sha,sealed,iso
        from prepare import code_hashes
        tag=sha(code_hashes())
        failures=result.errors+result.failures
        store=Store()
        sample='tests/synthetic/'+tag[:16]+'/synthetic_validation.json'
        report=dict(status='BLOCKED',completed=False,code_sha=tag,time=iso(),
            synthetic_only=store.get(sample) if store.has(sample) else None,
            tests=result.testsRun,passed=result.testsRun-len(failures)-len(result.skipped),
            failures=[dict(test=case.id(),last=trace.strip().splitlines()[-1][:220]) for case,trace in failures],
            blocked_processes=len(DENIED),real_model_calls=0)
        Store().put('tests/blocked-'+tag[:16]+'-'+str(__import__('time').time_ns())+'.json',sealed(report))
        raise SystemExit(1)
    from common import Store,sha,sealed
    from prepare import code_hashes,verify_old
    from verifier import lean_version
    store=Store()
    tag=sha(code_hashes())
    proof=store.get('tests/synthetic/'+tag[:16]+'/synthetic_validation.json')
    if proof['differences'] or proof['real_model_calls'] or proof['formal']!=10904 or not proof['synthetic']:
        raise SystemExit('synthetic qualification')
    from expand_stage2 import expansion_test
    evidence=dict(code_sha=tag,baseline=verify_old(),cases=result.testsRun,expansion=expansion_test(store,code_hashes()),
        lean=lean_version(),workers=4,unclosed_workers=len(remaining),real_calls=0,network_allowed=False,synthetic=proof)
    with store.lock():
        store.put('tests/qualification-'+tag[:16]+'.json',sealed(evidence))
    print('PASS · synthetic only · real dispatches 0 · qualification',sha(evidence))
