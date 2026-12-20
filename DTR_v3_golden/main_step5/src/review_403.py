"""Capture only metering counters, never model requests. A service denial is not a completed response."""
from common import *
from ledger_receipts import K,COUNTS,meter,boundary
def check():
    boundary();d=dbopen();d.execute('begin')
    ev=[dict(x) for x in d.execute("select s.id,s.p,s.arm,s.r,s.i,s.reqsha,s.response_sha,s.end,s.status,u.code from seats s join usage u using(id) where code=403 order by s.id")]
    require(ev and all(v['status']=='failed' for v in ev) and not d.execute("select 1 from seats where status not in ('ok','failed')").fetchone(),'settle all receipts first')
    dest=EV/('gateway_'+str(ev[-1]['id'])+'.json')
    require(not dest.exists(),'already reviewed')
    tot=d.execute('select * from totals').fetchone()
    raw=list(tot)[3:8];n=tot['n'];f=tot['f']
    empty=int(d.execute("select v from state where k='empty_total'").fetchone()[0])
    initial=json.loads(d.execute("select body from meters order by id limit 1").fetchone()[0])
    prior=json.loads(d.execute("select body from meters order by id desc limit 1").fetchone()[0])
    window=[json.loads(v[0]) for v in d.execute('select body from meters order by id desc limit 4')]
    end=d.execute('select max(id) from seats').fetchone()[0];d.close()
    stamps=[]
    for sec in (0,35,38,65):
        if sec:time.sleep(sec)
        boundary()
        x=meter('independent.403')
        require([x[k]-initial[k] for k in K]==raw and x['success_calls']-initial['success_calls']==n+empty,'nonzero delivery')
        b=x['failed_calls']-initial['failed_calls']
        require(0<=f-empty-b<=tot['rate_rejections'] and x['total_calls']==x['failed_calls']+x['success_calls'],'counter gap')
        require(D(x['summary_total'])-D(x['used'])>2400 and D(x['used'])-D(initial['used'])<2000,'balance')
        t={k:x[k] for k in COUNTS+('used','summary_total','currency','utc')}
        stamps.append(t)
        signal('account only',len(stamps),n,b,f-empty-b,x['used'])
    require(len({tuple(z[k] for k in COUNTS) for z in stamps+[prior]})==1 and dbopen().execute('select max(id) from seats').fetchone()[0]==end,'changed while checking')
    put(dest,dict(ids=[z['id'] for z in ev],denials=ev,frozen_as_of=end,provider_before_after=[{k:z[k] for k in list(COUNTS)+['utc','label']} for z in window[::-1]],
             observations=stamps,added_success=0,added_token_counters=[0]*5,local_accepted=n,provider_success_delta=n+empty,within_original_guards=True,
             inference_calls=0,source=fhash(Path(__file__))),locked=True)
if __name__=='__main__':check()
