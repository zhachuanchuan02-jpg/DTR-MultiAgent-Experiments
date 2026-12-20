"""Stop-only reconciliation of an unacknowledged transport. Cannot issue model traffic."""
from common import *
import fcntl,ledger
def reconcile():
    ledger.boundary()
    with (LOG/'dispatch.lock').open('a') as f:
        fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
        db=ledger.connect()
        require(not db.execute("select 1 from state where k='closed'").fetchone(),'closed')
        u=db.execute("select * from seats where status not in ('failed','ok') order by id").fetchall()
        require(u and len(u)<=12 and all(e['status']=='unknown' and e['end'] and e['answer'] for e in u),'not a completed network error')
        for e in u:
            rec=json.loads(e['answer'])
            require(rec['failure'] in ('URLError','TimeoutError','ConnectionResetError','ConnectionAbortedError','RemoteDisconnected','SSLError','BrokenPipeError') and rec['http']==0 and not rec['valid'] and 'usage' not in rec and sha(rec)==e['response_sha'] and sha(json.loads(e['request']))==rec['request_sha']==e['reqsha'],'ambiguous result')
        start=json.loads(db.execute('select body from meters order by id limit 1').fetchone()[0])
        totals=db.execute('select * from totals where id=1').fetchone()
        exp=list(totals)[3:8]
        empty=int(db.execute("select v from state where k='empty_total'").fetchone()[0])
        n=totals['n']+empty;fail=totals['f']-empty
        actual=list(db.execute("select count(*),sum(prompt-cached),sum(cached),sum(completion),sum(reasoning),sum(total) from seats join usage using(id) where status='ok'").fetchone())
        require(actual==[n-empty]+exp,'usage totals wrong')
        readings=[];ids=[e['id'] for e in u]
        for j,delay in enumerate((0,17,20,20,20,20,21,32,52,64,90,100)):
            if delay:time.sleep(delay)
            x=ledger.meter('transport.'+str(ids[0])+'.'+str(j+1))
            with ledger.tx(db):
                k=db.execute('insert into meters(utc,label,used,body) values(?,?,?,?)',(x['utc'],x['label'],x['used'],canonical(x))).lastrowid
            append(LOG/'cost.jsonl',dict(x,idx=k))
            dc={key:x[key]-start[key] for key in ledger.COUNTS}
            matched=(dc['success_calls']==n and [dc[t] for t in ledger.K]==exp and dc['total_calls']==n+dc['failed_calls'] and fail-totals['rate_rejections']<=dc['failed_calls']<=fail+len(ids))
            signal('transport audit',ids,'read',j+1,'server minus ledger',dc['success_calls']-n,dc['failed_calls']-fail,'match',matched)
            require(dc['success_calls']<=n and D(x['used'])-D(start['used'])<ledger.STOP_AT and D(x['summary_total'])-D(x['used'])>=ledger.BALANCE_FLOOR,'additional charge or response, no retry')
            readings.append(dict(idx=k,utc=x['utc'],matched=matched,counts=dc,used=x['used']))
            if len(readings)>=7 and all(t['matched'] and t['counts']==dc for t in readings[-3:]) and seconds(readings[0]['utc'],x['utc'])>=115 and seconds(max(e['end'] for e in u),x['utc'])>125:break
        else:raise RuntimeError('ambiguous account, no retry')
        ledger.boundary()
        gap=max(0,fail+len(ids)-dc['failed_calls']-totals['rate_rejections'])
        require(0<=gap<=len(ids),'unexplained absence')
        report=dict(utc=x['utc'],ids=ids,responses=[e['response_sha'] for e in u],start_success=n,start_failed=fail,absent=gap,readings=readings,
                    decision='no provider success and no unmatched units. Retry missing responses only. Original error retained.')
        with ledger.tx(db):
            for e in u:
                require(db.execute("update seats set status='failed' where id=? and status='unknown' and response_sha=?",(e['id'],e['response_sha'])).rowcount==1,'race')
            # This ledger field is the tolerated failure-counter gap. 429 is still counted strictly by actual HTTP status.
            db.execute("update totals set f=f+?,rate_rejections=rate_rejections+? where id=1",(len(ids),gap))
            db.execute("insert into state values(?,?)",('transport.'+str(ids[0]),canonical(report)))
            db.execute('update waves set after_meter=? where after_meter is null',(k,))
        put(EV/('transport_'+str(ids[0])+'.json'),report,locked=True)
        db.close();signal('reconciled missing transport',ids,'provider token drift 0')
if __name__=='__main__':reconcile()
