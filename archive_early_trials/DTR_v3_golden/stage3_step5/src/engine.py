"""Independent Stage 3. Only the coordinator writes SQLite or schedules a wave."""
from common import *
from ledger import Writer,exclusive,check_live
from verifier import Pool,version
import sys,policy,protocol,queue,threading
from concurrent.futures import Future,ThreadPoolExecutor
def allocation(qs,states,blocks):
    order=read(DATA/'prior.json')['positions']
    eligible=[p for p in qs if not states[p]['solved']]
    result={}
    for j,p in enumerate(eligible):
        draw=order[j]['draw']
        choices=policy.decide(blocks[p]['events'],draw)
        require(choices==policy.audit_decide(blocks[p]['events'],draw),'decision mismatch')
        result[p]=dict(origin=sha(states[p]),position=j+1,draw=draw,order=order[j]['order'],actions=choices)
    return dict(eligible=eligible,assigned=result)
def stage(writer,jobs):
    """Separate one-seat result futures from branch workers to enforce barriers."""
    pending=queue.Queue();abort=threading.Event();lock=threading.Lock()
    def dispatch(p,a,r,requests):
        wait_for=Future()
        with lock:
            require(not abort.is_set(),'coordinator stopped')
            pending.put(((p,a,r,requests),wait_for))
        return wait_for.result()
    def wake():
        while True:
            try:yield pending.get_nowait()
            except queue.Empty:return
    with ThreadPoolExecutor(max_workers=3) as workers:
        active={workers.submit(job,dispatch) for job in jobs}
        batch=[]
        try:
            while active:
                for task in list(active):
                    if task.done():
                        active.remove(task);task.result()
                if not active:break
                try:batch=[pending.get(timeout=.5)]
                except queue.Empty:continue
                until=time.monotonic()+.7
                while len(batch)<min(3,len(active)):
                    try:batch.append(pending.get(timeout=max(0,until-time.monotonic())))
                    except queue.Empty:break
                results=writer.dispatch([b[0] for b in batch])
                for (_,future),answers in zip(batch,results):future.set_result(answers)
                batch=[]
        finally:
            with lock:
                abort.set()
                for _,future in batch+list(wake()):
                    if not future.done():future.set_exception(RuntimeError('batch halted'))
            for t in active:t.cancel()
def run(base,io,qs,*,resume=True):
    require(bool(io.live)==(base==ROOT/'live'),'run type confusion')
    if io.live:
        from design import validate
        require(qs==validate(),'question drift')
    else:require(ROOT/'offline' in base.parents and all(p.startswith('T')for p in qs),'synthetic scope')
    with exclusive(base):
        check_live(base)
        if not resume:require(not (base/'run.sqlite').exists() and not (base/'request').exists(),'pass --resume')
        version()
        with Pool(3) as lean:
            checks=[lean.call(lambda w,x:w.static(x),q)for q in qs.values()]
            require(all(task.result()['ok']for task in checks),'static validation failure')
            writer=Writer(base,io,qs)
            try:
                writer.start()
                frozen={};blocks={}
                def prefix(q,dispatch):
                    state,doc=protocol.play(q,'prefix',[],None,lean,dispatch,base)
                    frozen[q['id']]=state;blocks[q['id']]=doc
                stage(writer,[lambda dispatch,q=q:prefix(q,dispatch) for q in qs.values()])
                require(set(frozen)==set(blocks)==set(qs),'prefix incomplete')
                selection=allocation(qs,frozen,blocks)
                put(base/'data/selection.json',selection,locked=True)
                writer.progress()
                def suffix(p,dispatch):
                    entry=selection['assigned'][p]
                    for arm in entry['order']:
                        protocol.play(qs[p],arm,entry['actions'][arm],frozen[p],lean,dispatch,base)
                stage(writer,[lambda dispatch,p=p:suffix(p,dispatch)for p in selection['eligible']])
                expected=8*len(qs)+72*len(selection['eligible'])
            finally:
                if sys.exc_info()[0] is not None:writer.close()
        try:return writer.complete(expected)
        finally:writer.close()
