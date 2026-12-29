"""Pure design arithmetic; reads only Gate 1.5 outcomes and historical stratum totals.
No generator, item sampler, task creation, or main-study authorization.
"""
from pathlib import Path
import json,math,csv
import numpy as np
from decimal import Decimal as D, ROUND_CEILING
from scipy.stats import binom,betabinom
from functools import lru_cache
R=Path(__file__).resolve().parents[1]
def up(x):return float(D(str(round(float(x),8))).quantize(D('.01'),rounding=ROUND_CEILING))
def rd(path):return json.loads((R/path).read_bytes())
def save(name,x):(R/'analysis'/name).write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def rates(y):
    return dict(n=len(y),mean=float(np.mean(y)),median=float(np.median(y)),p90=float(np.quantile(y,.90)),unit=up(np.quantile(y,.90)),total=float(sum(y)))
def mass(n,k,p):
    return math.comb(n,k)*p**k*(1-p)**(n-k)
@lru_cache(None)
def power(n,delta=.10,d=.3,alpha=.05):
    # Marginal exact one-sided power at one endpoint, not joint power.
    pi=(1+delta/d)/2
    return sum(mass(n,i,d)*sum(mass(i,j,pi) for j in range(i+1)
        if sum(math.comb(i,v) for v in range(j,i+1))<=alpha*2**i) for i in range(n+1))
def plan():
    assert (R.parent/'GATE1_5_CLOSED').is_file()
    a=rd('analysis/account.json');o=rd('analysis/second_counts.json');assert o['consistent']
    with (R/'analysis/cost_by_arm.csv').open() as f:arms=list(csv.DictReader(f))
    assert len(arms)>=8 and all(int(x['n'])==12 for x in arms)
    groups={'pre':[x for x in arms if x['arm']=='prefix'],'post':[x for x in arms if x['arm']!='prefix'],'all':arms}
    for condition in ['on0','on2','on4','off0','off2','off4']:
        groups[condition]=[x for x in arms if x['arm']==condition]
    price={k:rates([float(x['amount_cny']) for x in g]) for k,g in groups.items() if g}
    direct={k:rates([float(x['amount_cny']) for x in g if x['basis']=='matched meter boundaries']) for k,g in groups.items() if any(x['basis']=='matched meter boundaries' for x in g)}
    assert len(groups['pre'])==8
    gate=up(a['project_reserved']);u=o['unsolved']
    strata={x['id']:x['stratum'] for x in rd('data/calibration.json')}
    cs=sum(strata[j]=='C' for j in u);bs=len(u)-cs
    # These are counts only, categorized by the archived topic labels. No main item is selected.
    historic={'alg':13,'number':7,'discrete':3,'analysis':6}
    @lru_cache(None)
    def dist(q):
        def mix(total,success,m):return betabinom.pmf(np.arange(m+1),m,success+.5,total-success+.5)
        return np.convolve(mix(5,cs,5*q),mix(3,bs,3*q))
    def provision(n):
        q=next(s for s in range(1,301) if float(dist(s)[n:].sum())>=.85)
        m=8*q
        c={k:(2 if k=='analysis' else 1)*q for k in historic}
        b={k:2*q-c[k] for k in c}
        reuse={k:min(c[k],historic[k]) for k in c}
        new={k:dict(C=c[k]-reuse[k],Bplus=b[k]) for k in c}
        point=float(np.convolve(binom.pmf(np.arange(5*q+1),5*q,cs/5),
                           binom.pmf(np.arange(3*q+1),3*q,bs/3))[n:].sum())
        return dict(m=m,groups=q,reuse=sum(reuse.values()),reuse_domains=reuse,added=new,add_C=5*q-sum(reuse.values()),
               add_Bplus=3*q,total_add=m-sum(reuse.values()),pred=float(dist(q)[n:].sum()),point=point,
               one_less=float(dist(q-1)[n:].sum()) if q>1 else 0)
    post=price['post'];pre=price['pre']
    scenarios=[]
    for n in range(24,41):
        alloc=provision(n)
        for name in ['B','C']:
            b=math.ceil(n/4)
            extra=18 if name=='C' else 0
            z=8*(n+b) if name=='B' else 6*(n+b)+2*extra
            m=alloc['m']
            planned=round(gate+m*pre['unit']+z*post['unit'],2)
            mean=round(gate+m*pre['mean']+z*post['mean'],2)
            row=dict(scheme=name,n=n,b=b,supplement=extra,**alloc,arms=z,calls=12*(m+z),
                cumulative_p90=planned,cumulative_mean=mean,gate=gate,stage=round(planned-gate,2),to_270=round(270-planned,2),
                to_300=round(300-planned,2),cost_limit_per_arm=round((270-gate-m*pre['unit'])/z,5),
                p10=power(n,.1),p20=power(n,.2),approved=False)
            scenarios.append(row)
    picks={}
    for key in ['B','C']:
        feasible=[r for r in scenarios if r['scheme']==key and r['cumulative_p90']<=250]
        picks[key]=max(feasible,key=lambda x:x['n']) if feasible else None
    info=dict(stage='proposal only',approved=False,fee=price,fee_direct_only=direct,units='CNY per 12 completed calls',
              unsolved_by_stratum={'C_of_5':cs,'Bplus_of_3':bs},gate=gate,current_C_counts_by_domain=historic,
              assumptions='independent per-stratum Jeffreys Beta(0.5,0.5) reference model, 85% planning threshold, batches of 8 candidates, P90 rounded up to cent, no additional percentage premium, cumulative target 250',
              options=picks,comparison=scenarios)
    save('planning.json',info)
    flat=[{k:v for k,v in d.items() if type(v)!=dict} for d in scenarios]
    with (R/'analysis/planning.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(flat[0]));w.writeheader();w.writerows(flat)
    print('fee',price['pre'],price['post'])
    for opt in picks:print(opt,picks[opt])
if __name__=='__main__':plan()
