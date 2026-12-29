"""Read-only server accounting evidence for HTTP completions with no accessible choice."""
from common import *
import fcntl,ledger
def sample():
    ledger.boundary()
    with (LOG/'dispatch.lock').open('a') as f:
        fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
        db=ledger.connect()
        seats=db.execute("select id,answer,response_sha,reqsha,end,request from seats where status='unknown' order by id").fetchall()
        require(0<len(seats)<=12,'no unconfirmed seats')
        ids=[];errors=[]
        for z in seats:
            t=json.loads(z['answer'])
            require(t['failure']=='IndexError' and t['valid']==False and t['http']==0 and sha(t)==z['response_sha'] and sha(json.loads(z['request']))==t['request_sha']==z['reqsha'] and t['local_output']==0 and 'usage' not in t,'not the same incident')
            ids.append(z['id']);errors.append(z['response_sha'])
        start=json.loads(db.execute('select body from meters order by id limit 1').fetchone()[0])
        totals=db.execute('select * from totals').fetchone();n=totals['n']
        prior=db.execute("select count(*) from seats where status='failed' and json_extract(answer,'$.failure')='IndexError'").fetchone()[0]
        readings=[]
        for j,delay in enumerate((0,18,20,20,20,20,21,30,40)):
            if delay:time.sleep(delay)
            x=ledger.meter('empty.'+str(ids[0])+'.'+str(j+1))
            with ledger.tx(db):
                k=db.execute('insert into meters(utc,label,used,body) values(?,?,?,?)',(x['utc'],x['label'],x['used'],canonical(x))).lastrowid
            append(LOG/'cost.jsonl',dict(x,idx=k))
            v={key:x[key]-start[key] for key in ledger.COUNTS}
            diff=[v[t]-y for t,y in zip(ledger.K,list(totals)[3:8])]
            signal('empty audit',ids,'reading',j+1,'server success surplus',v['success_calls']-n-prior,'five usage deltas',diff)
            readings.append(dict(idx=k,utc=x['utc'],counts=v,used=x['used'],deltas=diff))
            require(v['success_calls']-n-prior==len(ids) and not any(diff) and v['total_calls']==v['success_calls']+v['failed_calls'],'evidence mismatch')
            require(0<=totals['f']-prior-v['failed_calls']<=totals['rate_rejections'],'other charge')
            if len(readings)>=7 and seconds(readings[0]['utc'],x['utc'])>=115 and seconds(max(z['end'] for z in seats),x['utc'])>=125 and all(a['counts']==v for a in readings):break
        else:raise RuntimeError('unsettled')
        report=dict(ids=ids,receipts=errors,success_before=n,other_no_choice=prior,readings=readings,
              interpretation='Gateway successes without accessible first choice. Nonnegative counter totals imply zero in all five columns per receipt. Distinct from accepted response with finish=length.')
        put(EV/('empty_'+str(ids[0])+'.json'),report,locked=True)
if __name__=='__main__':sample()
