"""Meter first. Window boundaries are estimated when service reporting lags. No trial effects are read."""
from meter import *
from tables import write_csv
from design import A
import numpy as np
from decimal import Decimal as N
from collections import defaultdict
def settlement():
    records=collect();moves,base,last=getchanges()
    assert not any(counters(records,base,last).values())
    m=read(ROOT/'checks/FinalAccount.json')
    assert m['ok'] and m['differences']==0 and m['forward']==m['reverse']
    v=m['forward'];n=len(records)
    assert n==v['valid']and n%12==0
    obs=[];high=0
    for a in moves:
        micro=round(1e6*a['delta'])
        if micro>high:
            obs.append(a);high=micro
    assert N(str(high))/10**6==N(v['cash'])
    assert len(obs)==len(v['windows'])
    z=np.array([[x['input'],x['output'],x['cache']]for x in records],dtype=float)
    cum=np.vstack([np.zeros(3),z.cumsum(axis=0)])
    prices=np.array([7.026377,18.896265,.724626])
    y=np.rint(np.array([x['delta']for x in obs])*1e6)
    def assign(coef):
        # Infer a cut from a *single posted increment*, conditioning on the preceding
        # cut. Avoid carry-over of small price residuals across hundreds of windows.
        expected=cum@coef;old=0;seq=[];gaps=[]
        for step,amount in zip(obs,np.diff(np.r_[0.,y])):
            residual=np.abs(expected[old+1:step['calls']+1]-expected[old]-amount)
            assert len(residual)>1
            order=np.argsort(residual)
            gaps.append(float(residual[order[1]]-residual[order[0]]))
            old+=1+int(order[0]);seq.append(old)
        return np.array(seq),np.array(gaps)
    prior_cuts,prior_gap=assign(prices)
    cuts=prior_cuts.copy()
    assert cuts[0]>0 and np.all(np.diff(cuts)>0)
    X=np.diff(cum[np.r_[0,cuts]],axis=0);Y=np.diff(np.r_[0.,y])
    prices=np.linalg.lstsq(X,Y,rcond=None)[0]
    confirmed,gaps=assign(prices)
    assert (prices>0).all() and np.array_equal(confirmed,cuts)
    assert min(min(gaps),min(prior_gap))>0
    errors=X@prices-Y;leverage=np.einsum('ij,ji->i',X,np.linalg.pinv(X))
    loo=errors/(1-leverage)
    wts=z@prices
    receipts=rows(LOG/'batches.jsonl')
    tx={x['batch']:x for x in receipts}
    reason={0:'start'};basis={0:0.};windows=[]
    costs=np.zeros(n)
    for j,highcut in enumerate(cuts):
        b=int(highcut);a=int(cuts[j-1])if j else 0
        entry=obs[j];label=entry['label'];prior=tx.get(re.split(r'\.(?:pre|post)(?=\.|$)',label,maxsplit=1)[0])
        count=prior['before']['success_calls']-base['success_calls']if prior else -1
        use='pre'if count==b else 'end'if entry['calls']==b else 'fitted'
        reason[b]=use;basis[b]=float(y[j]/1e6)
        total=Y[j]/1e6
        costs[a:b]=wts[a:b]/wts[a:b].sum()*total
        approx=round(float(errors[j]/1e6),7)
        assert v['windows'][j]==[entry['t'],format(total,'.4f'),entry['calls']]
        windows.append(dict(window=j+1,from_call=a+1,to_call=b,desk_cny=round(total,4),cumulative_cny=basis[b],
            posted_utc=entry['t'],observed_after=entry['calls'],pre_count=count,cut_basis=use,label=label,
            runner_up_gap_cny=round(float(gaps[j])/1e6,8),fitted_minus_window=approx,loo_residual=round(float(loo[j]/1e6),7),stable_previous_rate=bool(b==prior_cuts[j])))
        for k in range(a,b):records[k].update(window=j+1,window_first=a+1,window_last=b,window_cny=round(total,4),basis='singleton'if b==a+1 and use!='fitted'and reason[a]!='fitted'else 'token allocation')
    lastcut=int(cuts[-1]);costs[lastcut:]=wts[lastcut:]/1e6
    for k in range(lastcut,n):
        records[k].update(window=len(obs)+1,window_first=lastcut+1,window_last=n,window_cny=round(float(costs[lastcut:].sum()),7),basis='unposted estimate')
    groups=defaultdict(list)
    for i,(x,c)in enumerate(zip(records,costs)):
        x.update(sequence=i+1,cny=round(float(c),9))
        groups[x['q'],x['arm']].append(i)
    data=[]
    for (q,arm),ii in groups.items():
        a=ii[0];b=ii[-1]+1
        assert b-a==len(ii)==12
        mm=a in basis and b in basis and 'fitted'not in [reason[a],reason[b]]
        val=round(float(costs[a:b].sum()),8)
        if mm:assert abs(val-(basis[b]-basis[a]))<1e-7
        ll=[records[k]['latency_s']for k in ii]
        inc=[x for x in windows if x['to_call']>=a+1 and x['from_call']<=b]
        lower=sum(x['desk_cny'] for x in inc if x['from_call']>=a+1 and x['to_call']<=b)
        upper=sum(x['desk_cny']for x in inc)+.85*max(0,b-max(lastcut,a))
        assert lower-1e-7<=val<=upper+1e-7
        data.append(dict(q=q,arm=arm,n=12,start_call=a+1,end_call=b,amount_cny=val,
                 basis='boundary aligned'if mm else 'includes pending'if b>lastcut else 'allocated within windows',
                 min_window_cny=round(lower,5),max_window_cny=round(upper,5),
                 per_call_cny=round(val/12,8),avg_seconds=round(float(np.mean(ll)),3),median_seconds=round(float(np.median(ll)),3),
                 p90_seconds=round(float(np.quantile(ll,.9)),3),**{k:sum(records[t][k]for t in ii) for k in ['input','cache','output','reasoning','tokens']}))
    tail=float(costs[lastcut:].sum())
    summary=dict(model='step-5',unit='CNY',opened=base['utc'],closed=last['utc'],opening_before_carry=v['opening'],previous_tail_charged=v['carry'],
        starting_used=base['used'],last_used=last['used'],previous_project=round(float(base['used'])-109.5799,4),
        success=v['valid'],failed=v['failed'],client_only=v['client_only'],status=v['statuses'],batches=v['batches'],reads=v['reads'],tokens=v['tokens'],peak_total=v['peak'],
        confirmed_cny=float(v['cash']),pending_calls=n-lastcut,estimated_tail=round(tail,7),
        stage_including_tail=round(float(v['cash'])+tail,7),project_peak=float(v['project']),project_including_tail=round(float(v['project'])+tail,7),
        project_guarded=round(max(float(v['project'])+.85*(n-lastcut),float(v['cash'])+tail+22.22),5),max_at_risk=float(v['max_at_risk']),
        price_per_million=dict(zip(['uncached','output','cache'],[round(float(t),6)for t in prices])),
        windows=len(obs),assignment='local posted increments + independent completion order',min_runnerup_gap=round(float(min(gaps))/1e6,8),meter_corroborated=sum(x['cut_basis']!='fitted'for x in windows),
        unaligned_windows=sum(x['cut_basis']=='fitted'for x in windows),counter_backsteps=sum(x['change']<0 for x in moves),
        aligned_arms=sum(x['basis']=='boundary aligned'for x in data),unstable_cuts=int(np.sum(cuts!=prior_cuts)),
        loo_mae=round(float(abs(loo).mean())/1e6,7),loo_max=round(float(abs(loo).max())/1e6,7),max_residual=round(float(abs(errors).max())/1e6,7))
    assert abs(sum(x['amount_cny']for x in data)-summary['stage_including_tail'])<1e-5
    write_csv(A/'calls.csv',records);write_csv(A/'cost_by_arm.csv',data);write_csv(A/'meter_windows.csv',windows)
    put(A/'account.json',summary)
    print('allocation',n,'valid',summary['confirmed_cny'],'estimated tail',summary['estimated_tail'],'pending',summary['pending_calls'],'residual',summary['max_residual'])
    return summary
if __name__=='__main__':settlement()
