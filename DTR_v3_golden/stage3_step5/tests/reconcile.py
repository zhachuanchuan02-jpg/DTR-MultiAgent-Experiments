"""Run the frozen non-network reconstruction a second time against the local dry run."""
import os,sys
sys.dont_write_bytecode=True
def offline(event,args):
    if event.startswith('socket.') or event=='subprocess.Popen':raise RuntimeError('strictly offline')
sys.addaudithook(offline)
from common import *
import review,ledger,contextlib,audit_money,paired_stats
from dry_run import fixtures,denied
def recheck(name):
    base=ROOT/'offline'/name
    require(base.parent==ROOT/'offline' and base.name.startswith('dry-'),'only simulated runs')
    info=read(base/'INFERENCE_COMPLETE.json')
    require(info['synthetic'] and info['ledger']==fhash(base/'run.sqlite'),'synthetic evidence')
    with contextlib.closing(ledger.sqlitefile(base/'run.sqlite'))as db:
        db.row_factory=ledger.sqlite3.Row
        data,meter,batches=ledger.recorded(db,base)
        rp=review.Replay(base,data)
        summary,pairs,checks=review.check_schedule(base,fixtures(),rp,data)
        paid=ledger.cashmap(data,meter)
        require(paid=={x['id']:int(x['units']) for x in data if x['status']=='ok'},'receipt allocation')
        result=audit_money.verify(data,meter,batches,paid)
        stats=paired_stats.compare(pairs)
        require(checks['seats']==248 and result['differences']==0 and stats['differences']==0,'replay')
        require(all(ledger.tokens(json.loads(x['answer'])['usage'])==audit_money.parse_ok(json.loads(x['answer'])['usage']) for x in data if x['status']=='ok'),'usage split')
        denied(lambda:ledger.check_live(base))
        replay2=review.Replay(base,[dict(x,request='{}') if x['id']==1 else x for x in data])
        denied(lambda:review.check_schedule(base,fixtures(),replay2,data))
        require(len({t['id']for t in data})==251,'attempts')
        out=dict(passed=True,synthetic=True,attempts=len(data),inputs=checks,usage=result['usage'],billing_differences=0,
            stats_hash=stats['path_a_sha256'],body_tamper_blocked=True,dispatch_blocked=True,network_calls=0)
        put(ROOT/'offline/reconcile.json',out)
        print(out)
if __name__=='__main__':recheck(sys.argv[1] if len(sys.argv)>1 else read(ROOT/'offline/dry_result.json')['folder'])
