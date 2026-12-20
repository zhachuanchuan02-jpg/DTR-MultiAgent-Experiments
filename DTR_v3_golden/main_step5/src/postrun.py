"""Run on the stopped ledger once. Never opens inference. Parallelism bounded to two Lean workers."""
from common import *
import subprocess,concurrent.futures
def run(script,*args):
    name=script+(''.join('_'+s.lstrip('-') for s in args) if args else '')
    signal('start',name)
    with (LOG/('audit_'+name+'.log')).open('a') as f:
        prog=subprocess.run([ROOT/'py',ROOT/'src'/(script+'.py'),*args],stdout=f,stderr=subprocess.STDOUT)
    signal('finished',name,prog.returncode)
    require(prog.returncode==0,name+' failed')
def accounts():
    for program in ('money','billing_b','traffic','stats_a'):run(program)
def finish():
    require((ROOT/'DISPATCH_STOPPED').exists() and (EV/'inference_complete.json').exists(),'dispatcher active')
    require(not (ROOT/'MAIN_STEP5_CLOSED').exists(),'already closed')
    run('settle','settle');run('replay');run('isolation')
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        accounts_done=pool.submit(accounts)
        run('certificates')
        accounts_done.result()
        neg=pool.submit(run,'negative')
        run('knowledge');neg.result()
        run('negative','--combine')
        b=pool.submit(run,'stats_b')
        run('knowledge_b');run('resources');b.result()
    run('dual');run('settle','close')
    require(read(ROOT/'MAIN_STEP5_CLOSED')['status']=='MAIN_STEP5_CLOSED','closure evidence')
    signal('main gate closed')
if __name__=='__main__':finish()
