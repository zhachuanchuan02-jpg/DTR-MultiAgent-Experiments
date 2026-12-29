"""P1 -> candidate P2 size and workload. Planning only. Never reads P2 outcomes.
Usage: python replan.py pilot.json --screen-cap 1200  (or --discordance 0.3)
"""
import argparse, json, math
from pathlib import Path
import numpy as np
from scipy.stats import binom,norm
from make_plan import ensure,plan

def size(d,delta=.08,hard_limit=5000):
    ensure(0<delta<=d<=1 and hard_limit>=600,'need 0 < delta <= d <= 1, limit >= 600')
    a=.05/3
    m=np.arange(hard_limit+1)
    c=binom.isf(a,m,.5)
    ensure(np.all(binom.sf(c,m,.5)<=a+1e-13) and np.all(binom.sf(c-1,m,.5)>a-1e-13),'invalid critical values')
    conditional=binom.sf(c,m,(1+delta/d)/2)
    def power(n):return float(binom.pmf(m[:n+1],n,d) @ conditional[:n+1])
    hit=next((n for n in range(10,hard_limit+1,10) if power(n)>=.90),None)
    # Scan starting at 600 independently. Exact discrete power need not increase at every n.
    final=next((n for n in range(600,hard_limit+1,10) if power(n)>=.90),None)
    report=lambda n:dict(n=n,per_contrast=power(n),joint_lower=max(0.,2*power(n)-1)) if n else None
    return dict(d=d,delta=delta,grid_limit=hard_limit,first_90=report(hit),reference=report(600),
                candidate=report(final),notes='Equal d and delta at both endpoints. Sensitivity scenario, not guaranteed power.')
def interaction(sd,delta=.08,n=600):
    # Normal sensitivity proxy, not the actual paired bootstrap test.
    ensure(sd>=0 and n>0 and delta>0,'invalid interaction scenario')
    q=norm.ppf(1-.05/12)
    return dict(sd=sd,delta=delta,n=n,half_width=float(q*sd/math.sqrt(n)),
                approx_n=math.ceil(((q+norm.ppf(.90))*sd/delta)**2))
def workload(n,screen,full_off=False,bridge=120):
    ensure(n>0 and screen>=0 and bridge>=0,'invalid counts')
    core=len(plan('budget','P2',full_off=full_off))
    jobs=n*core+min(n,bridge)*5
    calls=12*(jobs+screen)
    return dict(screen_cap=screen,eligible_target=n,post_forks=jobs,calls_including_screen=calls,
                possible_by_count=screen>=n,minimum_required_yield=n/screen if screen else None,
                base_usd_scenario=round(calls*13.7*1.09/3600,2),in_token_cap=calls*4096,out_token_cap=calls*1024)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('pilot',nargs='?',type=Path)
    p.add_argument('--discordance',type=float);p.add_argument('--delta',type=float,default=.08)
    p.add_argument('--screen-cap',type=int,default=1200)
    p.add_argument('--bridge',type=int,default=120);p.add_argument('--full-off',action='store_true')
    a=p.parse_args()
    ensure((a.pilot is None)!=(a.discordance is None),'choose one pilot or one scenario')
    if a.pilot is not None:
        o=json.loads(a.pilot.read_text())
        ensure(o['phase']=='P1' and len(o['pilot_discordance_upper_95'])==6,'pilot output required')
        d=max(.30,*o['pilot_discordance_upper_95'].values())
    else:d=a.discordance
    ans=size(d,a.delta)
    ans['interaction_normal_sensitivity']=[interaction(sd) for sd in (.4,.6,.8)]
    if a.pilot is not None:
        ans['pilot_interaction_sensitivity']={label:(interaction(sd) if sd else 'No positive variance estimate')
            for label,sd in o.get('pilot_planning_gamma_sd',{}).items()}
    if ans['candidate']:
        ans['workload']=workload(ans['candidate']['n'],a.screen_cap,a.full_off,a.bridge)
    else:ans['workload']='No candidate within the grid. Do not proceed as powered.'
    print(json.dumps(ans,indent=2,allow_nan=False))

