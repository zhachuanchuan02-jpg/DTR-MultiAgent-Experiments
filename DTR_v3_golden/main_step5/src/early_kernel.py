"""Independent kernel workers for *completed* prefix and primary blocks only.
Not a final sign-off. The full audit later reconstructs every source and input digest,
validates each raw output, and adds complete repeat blocks. No model or account access.
"""
from common import *
from replay import Replay
from certificates import batches,process
from concurrent.futures import ThreadPoolExecutor
def run():
    p=Replay(partial=True);p.run()
    done=[v for v in p.jobs if not v['case']['tag'].split('.')[1].startswith('rep_')]
    require(len(p.qs)==320 and len(selection()['selected'])==150 and all((DATA/'blocks'/x/(a+'.json')).is_file() for x in selection()['selected'] for a in ARMS),'unfinished main block')
    root=AUDIT/'kernel'
    batch=batches(done)
    put(AUDIT/'primary_scope.json',dict(status='INTERIM',quota=20560,primary_goal_count=len(done),
           primary_digest=sha(done),slices=list(map(len,batch)),plan=fhash(DATA/'plan.json'),source=fhash(ROOT/'lean_env/CertifyNamed.lean')),locked=True)
    signal('frozen prefix and main primary checks',len(done),len(batch))
    # One local worker in this pass, so outstanding receipt handling can continue separately.
    sums=[]
    for j,tasks in enumerate(batch):
        checked=process(j,tasks,p.qs,root)
        require(len(checked)==len(tasks),'disagreement in frozen primary cohort')
        sums.append(len(checked))
    put(AUDIT/'primary_compilations.json',dict(status='INTERIM',sha=sha(done),claims=sum(sums),slices=sums,accepted=sum(sums),repeats=0))
    signal('completed primary sources, not a final gate',sum(sums))
if __name__=='__main__':run()
