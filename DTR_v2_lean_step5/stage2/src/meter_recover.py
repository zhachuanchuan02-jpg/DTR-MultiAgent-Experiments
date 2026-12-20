"""Authenticated cost read only. Never submits a prompt or disables certificate checks."""
from spending import *
from datetime import datetime
def settle():
    assert __debug__ and not STOP.exists()
    desk.boundary();historic();pinned()
    with (LOG/'dispatch.lock').open('a')as f:
        fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
        gaps={x.stem for x in FLIGHT.glob('*.json')}-{x['batch']for x in lines(LEDGER)}
        assert gaps=={'F1335.prefix.r1.s1234.try0'}
        label=gaps.pop()+'.post'
        for j in range(12):
            prior=[x for x in lines(BILLS)if x['label'].startswith(label)]
            sec=(datetime.fromisoformat(prior[-1]['utc'])-datetime.fromisoformat(prior[0]['utc'])).total_seconds()
            if len(prior)>=7 and sec>=120:print('stable period',sec);return
            try:
                r=desk.cost(label+'.manual'+str(len(prior)))
                print('meter read',r['utc'],r['success_calls']-2138,r['failed_calls']-35,r['delta'],flush=True)
            except RuntimeError:
                print('meter unavailable',utctime(),flush=True)
                time.sleep(min(90,20*(j+1)));continue
            time.sleep(20)
        raise RuntimeError('not reconciled')
if __name__=='__main__':settle()
