"""Counter-first recheck of cumulative money windows, independent of tariff fit.
A joint window gives a deterministic attribution interval only under nonnegative
charges and the stated event boundary. It is not a C.I.
"""
from pathlib import Path
import json,csv,collections
from decimal import Decimal as D
R=Path(__file__).resolve().parents[1]
def rows(p):return [json.loads(v) for v in (R/p).read_text().splitlines()]
def tab(f):return list(csv.DictReader((R/'analysis'/f).open()))
def check(final):
    if not __debug__:raise RuntimeError('requires assertions')
    ledger=rows('logs/billing.jsonl');q=next(x for x in ledger if x['label']=='Gate1_5_start')
    b={v['batch']:v for v in rows('logs/batches.jsonl')}
    first=next(x for x in ledger if D(x['delta'])>0)
    last=json.loads((R.parent/'analysis/account.json').read_text())
    assert b[first['label'].split('.post')[0]]['before']['success_calls']==q['success_calls']
    assert abs(D(first['delta'])-D(str(last['estimated_tail_cny'])))<D('.001')
    first_amount=D(first['used'])
    prev=first_amount;apex=[]
    for r in ledger:
        if D(r['used'])<=prev:continue
        lab=r['label'].rsplit('.',1)[0]
        aligned=lab in b and r['label'].endswith(('.post','.settle'))
        k=b[lab]['before']['success_calls']-q['success_calls'] if aligned else r['success_calls']-q['success_calls']
        apex.append((k,D(r['used'])-prev,r['label'],aligned))
        prev=D(r['used'])
    charges=tab('bill_windows.csv')
    assert len(charges)==len(apex)
    n0=0;seen={0:D('0')};blocks=[];identical=0
    for c,(k,v,label,batch) in zip(charges,apex):
        assert D(c['desk_cny'])==v and c['label']==label
        if k==int(c['to_call']):identical+=1
        else:
            raise ValueError('counter and amount boundary require investigation: '+label)
        assert k>n0 and n0+1==int(c['from_call'])
        blocks.append((n0+1,k,v));seen[k]=seen[n0]+v;n0=k
    assert seen[n0]==prev-first_amount
    arms=tab('cost_by_arm.csv');calls=tab('calls.csv')
    ranges=[]
    for arm in arms:
        a=int(arm['start_call']);z=int(arm['end_call']);n=z-a+1
        assert all(x['q']==arm['q'] and x['arm']==arm['arm'] for x in calls[a-1:z])
        y=D(arm['amount_cny'])
        assert abs(y-sum(D(v['cny']) for v in calls[a-1:z]))<D('0.000001')
        low=sum((v for u,t,v in blocks if a<=u and t<=z),D(0))
        high=sum((v for u,t,v in blocks if t>=a and z>=u),D(0))
        unposted=max(0,z-max(a-1,n0))
        if unposted:high+=D('.55')*unposted
        assert low<=y<=high
        direct=bool(a-1 in seen and z in seen)
        assert direct==(arm['basis']=='matched meter boundaries')
        if direct:assert seen[z]-seen[a-1]==y==low==high
        ranges.append(dict(question=arm['q'],arm=arm['arm'],n=n,boundary_aligned=int(direct),min_known_cny=str(low),max_with_reserve_cny=str(high),assigned=str(y),pending=unposted))
    if final:
        assert len(calls)==12*len(arms) and 8<=len(arms)<=32 and n0+sum(r['pending'] for r in ranges)==len(calls)
        with (R/'analysis/amount_bounds.csv').open('w',newline='') as fo:
            writer=csv.DictWriter(fo,fieldnames=list(ranges[0]));writer.writeheader();writer.writerows(ranges)
    out=dict(positive_high_water_windows=len(apex),independently_aligned=identical,through=n0,
             aligned_rows=sum(r['boundary_aligned'] for r in ranges),pre_batch_boundaries=sum(batch for _,_,_,batch in apex),posted=str(seen[n0]))
    if final:(R/'analysis/amount_check.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':
    import sys
    check('--interim' not in sys.argv)
