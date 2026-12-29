"""Close every paid execution entry point. No HTTP or model activity."""
import fcntl
from common import *
def close():
    with (ROOT/'logs/dispatch.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        path=ROOT/'GATE1_CLOSED'
        if path.exists():
            require(read(path)['closed'],'inconsistent guard')
            print('Gate 1 already closed')
            return
        calls=list((ROOT/'logs/calls').glob('*/*/*.json'))
        main=list((ROOT/'logs/runs').glob('*/*.json'))
        cap=list((ROOT/'logs/cap_judgments').glob('*/*.json'))
        bills=rows(ROOT/'logs/billing.jsonl')
        start=next(b for b in bills if b['label']=='Gate1_guard_baseline')
        require(len(calls)==444 and len(main)==35 and len(cap)==6,'completed request count')
        require(bills[-1]['success_calls']-start['success_calls']==len(calls),'unreconciled account')
        identifiers={x['id'] for x in read(ROOT/'data/calibration.json')};sel=set(read(ROOT/'data/inspection.json'))
        require({p.parent.parent.name for p in calls}==identifiers,'wrong targets')
        require({p.parent.name for p in cap}==sel and len(sel)==3,'wrong cap targets')
        require(all(len(read(p)['events'])==12 for p in main) and all(len(read(p)['events'])==4 for p in cap),'partial')
        require(len(list((ROOT/'logs/transmissions').glob('*.json')))==len(rows(ROOT/'logs/batches.jsonl')),'open batch')
        summary=dict(closed=True,closed_utc=utctime(),scope='Gate 1 only',receipts=len(calls),regular_runs=len(main),single_round_batches=len(cap),
            authorized_next_stages=[],dispatch='disabled',gate_ceiling_cny=35,project_ceiling_cny=300,
            main_plan_sha=sha(read(ROOT/'data/gate1_plan.json')),sensitivity_plan_sha=sha(read(ROOT/'data/cap_plan.json')))
        put(path,summary,locked=True)
        print(summary)
if __name__=='__main__':close()
