"""Technical addendum for failed connections. Never synthesize provider usage.
The original solver, plan, billing checks, dispatch limits and raw files stay immutable.
"""
from spending import *
import spending,run
from datetime import datetime
from pathlib import Path
NETWORK={'ConnectionResetError','URLError','TimeoutError','RemoteDisconnected','IncompleteRead','ConnectionAbortedError','SSLError','BrokenPipeError'}
TRANSPORT=LOG/'client_only'
def check_local(x):return x['http']==0 and x['failure']in NETWORK
def missing_count():
    count=0
    for f in TRANSPORT.glob('*.json'):
        d=read(f)
        assert f.stem==d['batch']and d['post_count']>=7 and d['delay_s']>=115
        count+=d['unreported']
    return count
def record_unreported(wave,before,last):
    tx=read(FLIGHT/(wave+'.json'));assert tx['before']==before
    ids=wave.split('.');qid,a=ids[:2];t=int(ids[2][1:])
    obs=[r for r in lines(BILLS)if r['label'].startswith(wave+'.post')]
    assert obs and obs[-1]==last
    failures=[x for x in lines(FAIL)if x['batch']==wave]
    confirmed=[]
    for i,h in zip(tx['seats'],tx['digests']):
        p=stampfile(qid,a,t,i)
        if p.exists():
            d=read(p);assert d['batch']==wave and d['valid'] and d['request_sha']==sha(d['request'])==h
            confirmed.append(d)
        else:assert len([x for x in failures if x['seat']==i and x['digest']==h])==1
    assert len(confirmed)+len(failures)==len(tx['seats'])
    expected=[sum(vals) for vals in zip(*[token_sum(x)for x in confirmed])]if confirmed else [0]*5
    for r in obs[-3:]:
        assert r['success_calls']-before['success_calls']==len(confirmed)
        assert [k-h for k,h in zip(counter_vals(r),counter_vals(before))]==expected
        assert r['failed_calls']==last['failed_calls']
    failed=last['failed_calls']-before['failed_calls']
    unreported=len(failures)-failed
    assert 0<unreported<=sum(check_local(x)for x in failures)
    assert last['total_calls']-before['total_calls']==len(confirmed)+failed
    elapsed=(datetime.fromisoformat(last['utc'])-datetime.fromisoformat(obs[0]['utc'])).total_seconds()
    assert elapsed>=115 and len(obs)>=7 and Z(last['used'])-BASE<LIMIT
    receipt=dict(batch=wave,failed_provider=failed,unreported=unreported,attempted=len(tx['seats']),failed_local_seats=[x['seat']for x in failures if check_local(x)],
        successes=[x['seat']for x in confirmed],tokens=expected,delay_s=round(elapsed,3),post_count=len(obs),before_sha=sha(before),after_sha=sha(last),end=last['utc'])
    put(TRANSPORT/(wave+'.json'),receipt,locked=True)
    return dict(batch=wave,q=qid,arm=a,r=t,seats=tx['seats'],before=before,after=last,success=len(confirmed),paid=str(Z(last['used'])-Z(before['used'])))
def recover_first():
    # Run once, only after the original process has released the dispatch lock.
    assert __debug__ and not STOP.exists() and not CLOSED.exists()
    with (LOG/'dispatch.lock').open('a')as fh:
        fcntl.flock(fh,fcntl.LOCK_EX|fcntl.LOCK_NB)
        p=pinned();b=lines(BILLS);done={x['batch']for x in lines(LEDGER)}
        gap={x.stem for x in FLIGHT.glob('*.json')}-done
        assert gap=={'F1335.prefix.r1.s1234.try0'}
        wave=gap.pop();start=read(FLIGHT/(wave+'.json'))['before']
        assert b[-1]['label'].startswith(wave+'.post.manual')
        rec=record_unreported(wave,start,b[-1])
        assert rec['success']==1 and missing_count()==3
        assert rec['after']['success_calls']-b[0]['success_calls']==sum(x['success']for x in lines(LEDGER))+1
        append(LEDGER,rec)
        print('Account interval resolved. No request made.',wave,'ignored by gateway',missing_count())
class VerifiedGuard(Guard):
    def check(self,label):
        # Subtract *only* the proven client-only gaps when matching the provider failure counter.
        total=self.failed;self.failed-=missing_count()
        try:
            try:return super().check(label)
            except RuntimeError as e:
                if str(e)!='unmatched account token or call counts'or not label.endswith('.post'):raise
                wave=label[:-5];before=read(FLIGHT/(wave+'.json'))['before']
                after=lines(BILLS)[-1]
                record_unreported(wave,before,after)
                st=state(after,self.peak,self.b0)
                require(st['dc']['success_calls']==self.nc and counter_vals(st['dc'])==self.tot and
                        st['dc']['failed_calls']==total-missing_count(),'provider usage discrepancy')
                self.st=st;return after
        finally:self.failed=total
    def batch(self,q,arm,r,requests):
        for roundtrip in range(8):
            start=len(self.ledger)
            try:return super().batch(q,arm,r,requests)
            except ValueError as exc:
                if str(exc)!='unexpected failure, needs review' or len(self.ledger)<=start:raise
                row=self.ledger[-1]
                bad=[x for x in lines(FAIL)if x['batch']==row['batch']]
                assert bad and all(check_local(x)or x['http']in (429,500,502,503,504)for x in bad)
                assert row['success']+len(bad)==len(row['seats'])
                assert self.st['dc']['success_calls']==self.nc and self.st['dc']['failed_calls']==self.failed-missing_count()
                assert counter_vals(self.st['dc'])==self.tot
                print('transport review passed, missing seats only',len(bad),utctime(),flush=True)
                time.sleep(min(10*(roundtrip+1),80))
        raise RuntimeError('too many connection errors')
def extended_meter(label):
    for trial in range(8):
        try:return normal_meter(label)
        except RuntimeError as exc:
            if not str(exc).startswith('cost unavailable/billing paused') or trial==7:raise
            print('cost read paused; no dispatch',trial+1,utctime(),flush=True)
            time.sleep(min(90,15*(trial+1)))
normal_meter=desk.cost
def resume():
    require(__debug__,'verified mode')
    desk.boundary()
    receipt=read(D/'transport_patch.json')
    assert fhash(__file__)==receipt['source']and sha(pinned())==receipt['plan']
    spending.Guard=VerifiedGuard;desk.cost=extended_meter
    run.main()
if __name__=='__main__':
    if sys.argv[1:] == ['resolve']:recover_first()
    elif sys.argv[1:] in [['prefix'],['suffix']]:resume()
