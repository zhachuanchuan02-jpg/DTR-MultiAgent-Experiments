"""Planning unit costs derived from Gate 1. No task or replay executor."""
from common import *
import numpy as np
from group_facts import read_csv
from math import ceil,floor
from evidence import write_table
def up(x):return ceil(x*100-1e-9)/100
def capacity(g,cp,ca,m,n,b):
    bill=round(g+m*cp+10*(n+b)*ca,2)
    return dict(candidates=m,n=n,repeats=b,prefix_unit=cp,suffix_unit=ca,gate_allowance=g,
                pre_approved=0,requests_if_run=12*(m+10*(n+b)),cumulative=bill,
                to_250=round(250-bill,2),to_270=round(270-bill,2),to_300=round(300-bill,2),
                max_avg_suffix=(250-g-m*cp)/(10*(n+b)),within_plan=int(bill<=250))
def compute():
    rows=read_csv('cost_by_arm.csv')
    account=read(ROOT/'analysis/account.json')
    profile=read(ROOT/'analysis/cap_summary.json')['settings']
    qs={q['id']:q for q in read(ROOT/'data/calibration.json')}
    candidates=[r for r in rows if r['arm']=='prefix'];branches=[r for r in rows if r['arm']!='prefix' and not r['arm'].startswith('cap_')]
    require(len(candidates)==14 and len(branches)==21,'full pilot required')
    def c90(v):return float(np.quantile([float(r['amount_cny']) for r in v],.90))
    prefix=up(c90(candidates)*1.15)
    pC=up(c90([r for r in candidates if qs[r['q']]['stratum']=='C'])*1.15)
    suffix=up(c90(branches)*1.15)
    pending=account['call_count']-account['posted_through']
    gate=up(max(account['total_with_tail'],account['highwater_delta']+.55*pending))
    sizes=[60,78,86,93]
    matrix=[];maximum={}
    for m in sizes:
        rows=[capacity(gate,prefix,suffix,m,n,ceil(n/4)) for n in range(1,41)]
        matrix.extend(rows)
        maximum[m]=max((r['n'] for r in rows if r['within_plan']),default=0)
    reference=capacity(gate,prefix,suffix,93,24,6)
    mix=round(gate+49*prefix+44*pC+300*suffix,2)
    ratios={key:profile[key]['overall']['avg_cny']/profile['control']['overall']['avg_cny'] for key in ['cap_low','cap_medium']}
    # Sensitivity to the same R4 cost ratio propagating to all *post* calls.
    scenarios={k:round(gate+93*prefix+300*suffix*f,2) for k,f in ratios.items()}
    observed_sums=[sum(float(r['amount_cny']) for r in z) for z in (candidates,branches)]
    base=round(gate+93*observed_sums[0]/len(candidates)+300*observed_sums[1]/len(branches),2)
    out=dict(reference=reference,guarded_gate=gate,mean_cost_93_24_6=base,n_affordable_by_m=maximum,hard_prefix_unit=pC,
        mixed_stress_93=mix,ratios_R4=ratios,proportional_suffix_stress=scenarios,
        p90_pre=c90(candidates),p90_suf=c90(branches),mean_prefix=observed_sums[0]/14,mean_arm=observed_sums[1]/21)
    put(ROOT/'analysis/budget_plan.json',out)
    write_table('planning_only.csv',matrix)
    print(out)
    return out
if __name__=='__main__':compute()
