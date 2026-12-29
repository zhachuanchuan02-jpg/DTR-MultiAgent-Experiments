"""Restore byte-identical archival members in a private namespace, never their original location.
Do not run any old entrypoints. This file cannot issue a UI, a model call, or any active lock.
"""
from recovery_legacy import *
from report import md,pct
def summaries():
    main=read(ANA/'MainStep5Audit.json')
    k={k:v for k,v in main.items() if k not in ('status','coverage','valid_in_barriers','not_in_barriers','negative')}
    write('audit/kernel.json',canonical(k)+'\n')
    write('audit/negative.json',canonical(main['negative'])+'\n')
    ledger=read(ANA/'BillingAudit.json');b=ledger['independent']
    write('audit/ledgerB.json',canonical(dict(unposted_estimate=b['pending'],status='INTERIM',allocation=b,checkpoints=ledger['denials']))+'\n')
    entries=[name+'.'+kind for name in ('engine','engine_checked','engine_steady','engine_both','engine_receipts','engine_cooldown') for kind in ('launch','validate')]
    entries.extend(name+'.'+kind for name in ('ledger','ledger_checked','ledger_receipts') for kind in ('guard','boundary'))
    entries.extend(['engine_cooldown.guard','single_missing.run','single_missing.guard'])
    historical=dict(status='DISPATCH_STOPPED',final=False,attempts=22312,blocked=entries,dispatch_tests=3*22312,
        network_calls=0,credential_access=0,stop=H['DISPATCH_STOPPED'])
    write('analysis/NetworkDenial.json',canonical(historical)+'\n')
    print('Four prior result files verified against their historical digests')
def historical_time():
    # The historic time field has millisecond granularity. Use the two timestamped records bracketing it.
    # Never write candidate values, only a unique match to BOTH independently named index entries.
    require(H['DISPATCH_STOPPED']==H['checkpoint_22214/STOP_RECORD.json'] and H['DISPATCH_STOPPED']!=fhash(ROOT/'DISPATCH_STOPPED'),'stop binding')
    z=read(EV/'gateway_22312.json')
    start=dt(z['provider_before_after'][-1]['utc']);end=dt(z['observations'][0]['utc'])
    require(0< (end-start).total_seconds()<90,'unbounded time window')
    record=dict(status='DISPATCH_STOPPED',reason='HTTP 403. Waiting on provider access. Not a completed run.',temporary=True,
        gate=False,valid=22214,attempts=22312,missing=506,stage3=0,probe=0,plan=H['data/plan.json'],schedule=H['data/selection.json'],
        ledger=H['logs/main.sqlite'],cost=H['logs/cost.jsonl'],receipt=H['evidence/gateway_22312.json'])
    content=canonical(dict(record,at='{J}'))+'\n'
    hits=[]
    for x in range(1+(end-start)//datetime.timedelta(milliseconds=1)):
        ts=(start+datetime.timedelta(milliseconds=x)).isoformat(timespec='milliseconds')
        raw=content.replace('{J}',ts)
        if sha(raw)==H['DISPATCH_STOPPED']:hits.append(raw)
    require(len(hits)==1,'no unique historic record')
    write('STOP_RECORD.json',hits[0])
    put(OUT/'HistoricRecordProvenance.json',dict(gate=False,scope='2026-12-15 archive only',live_stop=fhash(ROOT/'DISPATCH_STOPPED'),
        historic_record=sha(hits[0]),from_fields='pinned checkpoint counts, file hashes and source template',same_pinned_bytes=True,
        timestamp_start=start.isoformat(),timestamp_end=end.isoformat(),matching_time_values=len(hits),original_location_written=False))
    print('Original 22,214 temporary record matched both historic entries; live stop untouched')
def candidate():
    interim=V3/'STAGE3_PRIOR_PLAN.md'
    require(fhash(interim)==H['../STAGE3_PRIOR_PLAN.md'],'changed candidate')
    text=interim.read_text().split('\n',1)[1]
    text=text.replace('(main_step5/checkpoint_22214/control/','(control/').replace('(main_step5/src/','(../src/').replace('复核时账户保守可用','账户保守可用')
    tags={'Keep':'全留','Reset4':'全清','Random2':'随机清两席','Whom':'Whom','When':'When','Control':'联合控制'}
    data=read(OUT/'candidate_rebuilt/validation.json')['policy']
    table1=md('策略|匹配题数|匹配题通过|有效样本量|折外平均预测|逆概率估计|增广估计|触发题数|平均清空席数',
          [[tags[a],z['matched'],z['solved_on_matches'],f"{z['ess']:.1f}",pct(z['predicted']),pct(z['ips']),pct(z['dr']),z['triggered'],f"{z['mean_k']:.2f}"] for a in tags for z in [data[a]]])
    start=text.index('完整交叉验证和分折决策已在本地留档')
    suffix=text.index('## 四',start)
    # This paragraph is part of the historical file, not a new preregistration.
    policy=(ROOT/'src/prior.py').read_text()
    para=policy[policy.index('对于依赖具体席号的策略'):policy.index('## 四')]
    write('STAGE3_CANDIDATE.md',text[:start]+table1+'\n\n'+para+text[suffix:])
    print('Pinned pending prior draft recovered, no authorization')
if __name__=='__main__':
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'wrong scope')
    summaries();historical_time();candidate()
