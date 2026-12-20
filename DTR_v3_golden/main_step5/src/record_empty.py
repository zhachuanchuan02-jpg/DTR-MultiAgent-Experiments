"""Post only reconciled no-choice failures, retaining the original error and receipt. No model calls."""
from common import *
import fcntl,ledger
def mark():
    ledger.boundary()
    with (LOG/'dispatch.lock').open('a') as f:
        fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB);db=ledger.connect()
        items=db.execute("select id,answer,response_sha,end from seats where status='unknown' order by id").fetchall()
        require(len(items)>0 and not db.execute("select 1 from seats where status in ('inflight','reserved')").fetchone(),'inflight')
        ids=[r['id'] for r in items]
        path=EV/('empty_'+str(ids[0])+'.json');e=read(path)
        require(ids==e['ids'] and e['receipts']==[r['response_sha'] for r in items],'error binding')
        require(all(sha(json.loads(r['answer']))==r['response_sha'] and json.loads(r['answer'])['failure']=='IndexError' and json.loads(r['answer'])['http']==0 and not json.loads(r['answer'])['valid'] for r in items),'other failure')
        readings=e['readings']
        require(len(readings)>=7 and seconds(readings[0]['utc'],readings[-1]['utc'])>=115 and seconds(max(z['end'] for z in items),readings[-1]['utc'])>=125,'unsettled')
        t=db.execute('select * from totals').fetchone()
        old=db.execute("select count(*) from seats where status='failed' and json_extract(answer,'$.failure')='IndexError'").fetchone()[0]
        require(old==e['other_no_choice'] and t['n']==e['success_before'],'old ledger mismatch')
        base=json.loads(db.execute('select body from meters order by id limit 1').fetchone()[0])
        sums=list(db.execute("select count(*),sum(prompt-cached),sum(cached),sum(completion),sum(reasoning),sum(total) from usage join seats using(id) where status='ok'").fetchone())
        for y in readings:
            d=json.loads(db.execute('select body from meters where id=?',(y['idx'],)).fetchone()[0])
            diff={k:d[k]-base[k] for k in ledger.COUNTS}
            require(d['utc']==y['utc'] and diff==y['counts']==readings[-1]['counts'] and sum(abs(x) for x in y['deltas'])==0,'meter sample')
            require(sums==[diff['success_calls']-old-len(ids)]+[diff[k] for k in ledger.K],'unexplained usage')
            require(0<=t['f']-old-diff['failed_calls']<=t['rate_rejections'],'unexplained failure')
            require(D(d['used'])-D(base['used'])<ledger.STOP_AT and D(d['summary_total'])-D(d['used'])>=ledger.BALANCE_FLOOR,'budget')
        with ledger.tx(db):
            for i in ids:
                require(db.execute("update seats set status='failed' where id=? and status='unknown'",(i,)).rowcount==1,'unknown update')
            db.execute('update totals set f=f+? where id=1',(len(ids),))
            db.execute('insert into state values(?,?)',('no_choice.'+str(ids[0]),canonical(dict(ids=ids,evidence=fhash(path)))))
            db.execute('insert or replace into state values(?,?)',('empty_total',str(old+len(ids))))
        db.close();signal('confirmed no-choice results, zero token consumption',ids)
if __name__=='__main__':mark()
