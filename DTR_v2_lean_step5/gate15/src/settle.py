"""Model-free account reconciliation. Never sum positive deltas: cached
balance can move backward. Per-call allocation is labeled, not a receipt.
"""
from meter import *
import csv,numpy as np
from evidence import write_table
from statistics import median
def money_reconcile(strict=True):
    calls=collect()
    movements,first,last=getchanges()
    if strict:
        require(all(v==0 for v in counters(calls,first,last).values()),'scope changes in token ledger')
        require(last['success_calls']-first['success_calls']==len(calls),'foreign account activity')
        require(len(calls)>0 and len(calls)%4==0,'unfinished batch')
    groups=defaultdict(list)
    for i,x in enumerate(calls):groups[x['q'],x['arm']].append(i)
    X=np.array([[r[k] for k in ('input','output','cache')] for r in calls],dtype=float)
    cum=np.vstack((np.zeros(3),X.cumsum(axis=0)))
    batches={r['batch']:r for r in rows(LOG/'batches.jsonl')}
    peak=0;obs=[]
    for line in movements:
        val=round(1e6*line['delta'])
        if val>peak:
            peak=val
            obs.append(line.copy())
    # Match only account changes to possible prior token prefixes. Never
    # select a point after the service's recorded call count. Handle a
    # stale replica by retaining only the high-water frontier.
    y=np.array([o['delta'] for o in obs])*1e6
    price=np.array([7.,18.9,.75])
    for iteration in range(6):
        fitted=cum@price
        ix=np.array([int(np.argmin(abs(fitted[:o['calls']+1]-o['delta']*1e6))) for o in obs])
        require(np.all(np.diff(ix)>0),'ambiguous balance book')
        A=np.diff(cum[np.r_[0,ix]],axis=0)
        vals=np.diff(np.r_[0.,y])
        price=np.linalg.lstsq(A,vals,rcond=None)[0]
    dev=(A@price-vals)/1e6
    require(np.all(price>0),'invalid accounting fit')
    errors=[]
    for i in range(len(obs)):
        mask=np.arange(len(obs))!=i
        p=np.linalg.lstsq(A[mask],vals[mask],rcond=None)[0]
        errors.append((A[i]@p-vals[i])/1e6)
    expected=(X@price)/1e6
    alloc=np.zeros(len(X))
    cuts={0:0.}
    measured={0:True}
    windows=[]
    a=0
    for j,b in enumerate(ix):
        b=int(b);rec=obs[j]
        # Direct alignment evidence, available when the balance changed
        # exactly on an isolated subsequent request. Independently check
        # that the sum of token-based fitted costs is closest to that cut.
        key=rec['label'].split('.post')[0].split('.settle')[0]
        label=batches.get(key)
        pre=(label['before']['success_calls']-first['success_calls']) if label else None
        corroborated=bool(pre==b or b==rec['calls'])
        cuts[b]=float(y[j]/1e6);measured[b]=corroborated
        norm=vals[j]/1e6
        alloc[a:b]=expected[a:b]*norm/expected[a:b].sum()
        for k in range(a,b):
            calls[k].update(window=j+1,window_start=a+1,window_end=b,window_cny=round(norm,4),window_source='observed',call_basis='singleton' if a+1==b and corroborated and measured.get(a) else 'token allocation')
        windows.append(dict(window=j+1,from_call=a+1,to_call=b,posted=rec['t'],observed_after=rec['calls'],prior_batch_count=pre,
                            check=corroborated,desk_cny=round(norm,4),cumulative_cny=cuts[b],fitted_minus_desk_cny=round(dev[j],7),
                            held_out_resid_cny=round(errors[j],7),label=rec['label']))
        a=b
    if a<len(X):
        alloc[a:]=expected[a:]
        for k in range(a,len(X)):
            calls[k].update(window=len(obs)+1,window_start=a+1,window_end=len(X),window_cny=round(sum(alloc[a:]),6),window_source='unposted',call_basis='pending estimate')
    for i,r in enumerate(calls):
        r.update(sequence=i+1,cny=round(float(alloc[i]),8))
    roll=[]
    for (q,arm),sel in groups.items():
        a=min(sel);b=max(sel)+1
        expected=12
        require(len(sel)==b-a and (not strict or b-a==expected),'not contiguous')
        ll=[calls[x]['latency_s'] for x in sel]
        ls=[calls[x] for x in sel]
        boundary=a in cuts and b in cuts and measured[a] and measured[b]
        amt=cuts[b]-cuts[a] if boundary else float(alloc[a:b].sum())
        basis='matched meter boundaries' if boundary else 'includes pending' if b>ix[-1] else 'allocated within posted windows'
        roll.append(dict(q=q,arm=arm,n=b-a,start_call=a+1,end_call=b,amount_cny=round(amt,6),basis=basis,
                         per_call_cny=round(amt/len(sel),6),avg_s=round(float(np.mean(ll)),3),median_s=round(float(np.median(ll)),3),
                         p90_s=round(float(np.quantile(ll,.9)),3),**{k:sum(x[k] for x in ls) for k in ('input','cache','output','reasoning','tokens')}))
    summary=dict(fee_unit='CNY',call_count=len(calls),opening=first['used'],last=last['used'],last_utc=last['utc'],highwater_delta=peak/1e6,posted_through=int(ix[-1]),
                 estimated_tail_cny=round(float(alloc[ix[-1]:].sum()),7),total_with_tail=round(float(alloc.sum()),7),
                 fit_cny_per_million=dict(zip(('uncached','output','cached'),[round(float(v),6) for v in price])),
                 fit_windows=len(obs),corroborated=sum(measured.values())-1,window_loo_max_abs_cny=round(max(map(abs,errors)),7),
                 window_loo_mean_abs_cny=round(float(np.mean(np.abs(errors))),7),max_fit_abs_cny=round(float(np.max(np.abs(dev))),7),
                 matched_arms=sum(r['basis']=='matched meter boundaries' for r in roll),count_discrepancy=counters(calls,first,last),
                 delayed_reads=sum(r['change']<0 for r in movements),model='step-5',attempts_delta=last['total_calls']-first['total_calls'],
                 failed_delta=last['failed_calls']-first['failed_calls'],total_tokens={k:sum(r[k] for r in calls) for k in ('input','cache','output','reasoning','tokens')})
    highraw=max(float(x['delta']) for x in rows(LOG/'billing.jsonl'))
    require(abs(highraw-.0666-peak/1e6)<1e-6,'cash mismatch')
    prior=read(ROOT.parent/'analysis/account.json')
    gate1=round(prior['highwater_delta']+.0666,4)
    summary.update(opening_before_carry='121.1912',carry_window='.0666',previous_four_estimate=prior['estimated_tail_cny'],
        adjusted_gate1=gate1,highwater_including_carry=highraw,project_highwater=round(highraw+prior['highwater_delta'],4),
        project_with_tail=round(gate1+summary['total_with_tail'],7),project_reserved=round(gate1+peak/1e6+.55*(len(calls)-int(ix[-1])),4))
    put(ROOT/'analysis/account.json',summary)
    write_table('bill_windows.csv',windows);write_table('calls.csv',calls);write_table('cost_by_arm.csv',roll)
    print(summary)
    return summary,roll,calls
if __name__=='__main__':
    import sys
    money_reconcile('--interim' not in sys.argv)
