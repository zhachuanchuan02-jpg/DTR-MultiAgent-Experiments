"""Cost-only readings under a temporary model stop. Never issues inference or modifies SQLite."""
from checkpoint_audit import *
import bill
def read_final():
    check()
    start=read(V/'post_audit_meter.json')
    rows0=rows(LOG/'cost.jsonl')
    last=rows0[-1]
    fields=list(start['values'])
    snaps=[dict(**start['values'],utc=start['utc'])]
    dest=V/'delayed_settlement.json'
    require(not dest.exists(),'prior closing record')
    for delay in [25,36,65,90,120,180]:
        time.sleep(delay)
        check()
        try:res=bill.fetch()
        except Exception as exc:signal('cost-only read unavailable',type(exc).__name__,getattr(exc,'code',0));continue
        sample=dict(utc=res['utc'],**{k:res[k] for k in fields})
        require(res['currency']=='CNY' and all(sample[k]==last[k] for k in fields if k!='used'),'other account activity')
        snaps.append(sample);signal('unchanged usage, current account spend',sample['used'])
        if len(snaps)>=4 and len({i['used'] for i in snaps[-3:]})==1 and seconds(snaps[0]['utc'],snaps[-1]['utc'])>120:break
    require(len(snaps)>=4 and len({i['used'] for i in snaps[-3:]})==1,'billing not stable')
    combined=[dict(t,currency='CNY',label='independent.after_pause.'+str(j),idx=len(rows0)+j) for j,t in enumerate(snaps,1)]
    put(dest,dict(status='INTERIM',meter_sha=fhash(LOG/'cost.jsonl'),base_id=last['idx'],base=last['used'],new=combined,changes_to_usage=0,inference_calls=0,script=fhash(Path(__file__))),locked=True)
    signal('final metering sample count',len(snaps))
def extra():
    check();x=read(V/'delayed_settlement.json')
    require(x['meter_sha']==fhash(LOG/'cost.jsonl') and x['script']==fhash(Path(__file__)),'settlement code')
    return x['new']
if __name__=='__main__':read_final()
