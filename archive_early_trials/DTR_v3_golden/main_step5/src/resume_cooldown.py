"""Single bounded invocation. No schedules, no background service, no dispatch outside engine."""
from common import *
import subprocess,fcntl
def main():
    with (LOG/'invocation.lock').open('a') as fd,(LOG/'execution.log').open('a') as logfile:
        fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
        while True:
            require(not (ROOT/'MAIN_STEP5_CLOSED').exists() and not (ROOT/'DISPATCH_STOPPED').exists(),'closed')
            db=dbopen();open_items=[dict(x) for x in db.execute("select id,attempt,status,json_extract(answer,'$.failure') why from seats where status not in ('failed','ok')")]
            n=db.execute('select n from totals').fetchone()[0]
            nf=db.execute("select count(*) from usage where code=0").fetchone()[0]
            db.close()
            if open_items:
                require(all(z['status']=='unknown' and z['attempt']<4 for z in open_items) and nf<=max(10,n//20),'review delivery')
                if all(v['why']=='IndexError' for v in open_items):
                    require(len(list(EV.glob('empty_*.json')))<=7,'persistent empty responses')
                    subprocess.run([ROOT/'py',ROOT/'src/empty_check.py'],check=True)
                    subprocess.run([ROOT/'py',ROOT/'src/record_empty.py'],check=True)
                else:subprocess.run([ROOT/'py',ROOT/'src/reconcile_receipts.py'],check=True)
            result=subprocess.run([ROOT/'py',ROOT/'src/engine_cooldown.py','main'],stdout=logfile,stderr=subprocess.STDOUT)
            if result.returncode==0:
                require((ROOT/'DISPATCH_STOPPED').exists(),'missing gate')
                signal('completed within authorized quota');return
            last=rows(LOG/'stops.jsonl')[-1];signal('engine stop',last['failure'],last['problem'])
            require(last['failure']=='BudgetStop' and last['problem'] in ('another lane halted','delivery check needed','dispatch halted'),'inspect next step')
            db=dbopen()
            require(db.execute("select count(*) from seats where status='unknown'").fetchone()[0]>0,'no unresolved delivery')
            db.close()
if __name__=='__main__':main()
