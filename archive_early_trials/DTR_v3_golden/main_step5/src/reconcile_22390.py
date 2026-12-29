"""Local reconciliation of the six interrupted transmissions. No model client is called.
A recovery record has HTTP 0 (no response), null HTTP latency and null usage.
Its end is the upper bound from the first matching cost reading; it is NOT a provider receipt.
"""
from common import *
import fcntl,ledger_receipts as ledger
from isolation import check_old
CD=ROOT/'checkpoint_22390'
IDS=list(range(22491,22497))
def verify_boundary(c):
    x=read(CD/'boundary.json')
    require(x['ledger']==fhash(CD/'main.sqlite') and x['manifest']==fhash(CD/'remaining.csv'),'checkpoint change')
    seen=[list(row) for row in c.execute("select p,arm,r,i,id,reqsha,response_sha from seats where status='ok' and id<=22496 order by p,arm,r,i")]
    require(len(seen)==x['successful']==22390 and sha(seen)==x['prior_sha'],'successful history changed')
    done={tuple(y[:4]) for y in seen}
    outstanding={(y['p'],y['arm'],int(y['r']),int(y['seat'])) for y in csvrows(CD/'remaining.csv')}
    require(len(outstanding)==330 and not done&outstanding and all(a.startswith('rep_') for _,a,_,_ in outstanding),'pending seats')
    require(outstanding|done=={(p,a,r,i) for p,a in all_experiments() for r in ([1,2] if a=='prefix' else [3,4,5]) for i in S},'full population')
    return x,outstanding
def prepare():
    ledger.boundary()
    locked=[(LOG/name).open('r') for name in ('invocation.lock','dispatch.lock')]
    for fd in locked:fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
    require(not (EV/'inference_complete.json').exists() and not (EV/'transport_22491.json').exists(),'read-only after review')
    db=ledger.connect()
    x,outstanding=verify_boundary(db)
    require(fhash(LOG/'cost.jsonl')==x['cost'] and check_old()=={'DTR_v3_golden':111,'probe_run':333},'cost history or seals')
    old=db.execute("select * from seats where status not in ('failed','ok') order by id").fetchall()
    require([r['id'] for r in old]==IDS and all(r['status']=='inflight' and r['answer'] is None and r['response_sha'] is None and r['end'] is None for r in old),'inflight scope')
    require([[r[k] for k in ('id','p','arm','r','i','reqsha','begin')] for r in old]==x['inflight'],'interrupted claims')
    require(all((r['p'],r['arm'],r['r'],r['i']) in outstanding for r in old),'already solved')
    require(db.execute('select count(*) from usage where id>=22491').fetchone()[0]==0 and db.execute('select max(id) from seats').fetchone()[0]==22496,'late responses')
    require(tuple(db.execute('select n,f,total,rate_rejections from totals').fetchone())==(22390,100,58283723,9),'totals')
    require([t[0] for t in db.execute('select id from waves where after_meter is null order by id')]==[5689,5690],'waves')
    base=json.loads(db.execute('select body from meters order by id limit 1').fetchone()[0])
    last=json.loads(db.execute('select body from meters order by id desc limit 1').fetchone()[0])
    require(db.execute('select max(id) from meters').fetchone()[0]==11431,'meter boundary')
    readings=read(CD/'meter_readings.json')['readings']
    require(len(readings)==7 and seconds(readings[0]['utc'],readings[-1]['utc'])>=115,'observation interval')
    now=ledger.meter('interruption.22491.confirm')
    series=[dict(t,label='interruption.22491.'+str(j+1)) for j,t in enumerate(readings)]+[now]
    accepted=tuple(db.execute("select sum(prompt-cached),sum(cached),sum(completion),sum(reasoning),sum(total),count(*) from seats join usage using(id) where status='ok'").fetchone())
    require(accepted==(12088463,16167808,30027452,13808111,58283723,22390),'actual tokens')
    require(all(t['currency']=='CNY' and D(t['summary_total'])==5000 and D(t['used'])-D(base['used'])<ledger.STOP_AT and D(t['summary_total'])-D(t['used'])>=2400 for t in series),'budget')
    require(all([t[k]-base[k] for k in ledger.K]==list(accepted[:5]) and [t[k]-base[k] for k in ['success_calls','failed_calls','total_calls']]==[22395,92,22487] for t in series),'unknown counter')
    require([now[k]-last[k] for k in ('success_calls','failed_calls','total_calls')]==[2,6,8],'two late successes and six failures')
    late=tuple(db.execute('select sum(prompt-cached),sum(cached),sum(completion),sum(reasoning),sum(total) from usage where id in (22489,22490)').fetchone())
    require(late==tuple(now[k]-last[k] for k in ledger.K),'last two responses')
    require(seconds(max(r['begin'] for r in old),series[0]['utc'])>300,'request still possible')
    with ledger.tx(db):
        ledger.boundary()
        out=[];proofs=[];rows_meter=[]
        for t in series:
            k=db.execute('insert into meters(utc,label,used,body) values(?,?,?,?)',(t['utc'],t['label'],t['used'],canonical(t))).lastrowid
            rows_meter.append(dict(t,idx=k));out.append(dict(idx=k,utc=t['utc'],matched=True,counts={s:t[s]-base[s] for s in ledger.COUNTS},used=t['used']))
        for r in old:
            body=json.loads(r['request'])
            require(sha(body)==r['reqsha'],'request hash')
            y=dict(valid=False,http=0,failure='ExternalCancellationNoReceipt',request_sha=r['reqsha'],
                utc_start=r['begin'],utc_end=series[0]['utc'],latency_s=None,local_input=sum(ledger.count(m['content']) for m in body['messages']),
                local_output=0,local_reconciliation=True,end_semantics='upper bound at observed failed count; no wire receipt',proof=fhash(CD/'meter_readings.json'))
            require(db.execute("update seats set status='failed',end=?,answer=?,response_sha=? where id=? and status='inflight' and answer is null",(y['utc_end'],canonical(y),sha(y),r['id'])).rowcount==1,'race')
            proofs.append(sha(y))
            db.execute('insert into usage values(?,?,?,?,?,?,?,?,?,?)',(r['id'],None,None,None,None,None,y['local_input'],0,None,0))
        require(db.execute('update totals set f=f+6 where id=1 and n=22390 and f=100').rowcount==1,'no paid count change')
        require(db.execute('update waves set after_meter=? where after_meter is null and id in (5689,5690)',(k,)).rowcount==2,'after meter')
        z=dict(utc=now['utc'],ids=IDS,responses=proofs,start_success=22395,start_failed=95,absent=0,readings=out,
            decision='6 failed, 0 additional successes or tokens. Retry only missing responses. The first two late successes were retained.',
            receipt_state='local interruption records only, no HTTP receipt or measured latency',checkpoint=fhash(CD/'boundary.json'),
            source=fhash(Path(__file__)),old_lean_jobs=fhash(CD/'interrupted/lean_jobs.jsonl'),preexisting_successes=22390,extra_successful_ids=[22489,22490])
        db.execute("insert into state values('transport.22491',?)",(canonical(z),))
    for t in rows_meter:append(LOG/'cost.jsonl',t)
    put(EV/'transport_22491.json',z,locked=True)
    append(LOG/'stops.jsonl',dict(utc=now['utc'],failure='ExternalCancellation',problem='external interruption discovered and accounted for at this review time',observed=True,stack=[],last_result='2026-12-16T08:20:35.984+00:00',disposition='transport_22491.json'))
    verify_boundary(db);print('interruption reconciled',tuple(db.execute('select n,f,total,rate_rejections from totals').fetchone()),'eligible',len(outstanding),'checks',len(series))
    db.close()
if __name__=='__main__':prepare()

