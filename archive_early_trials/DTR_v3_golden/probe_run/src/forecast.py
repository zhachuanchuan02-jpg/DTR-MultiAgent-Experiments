"""Post-close planning only. No target loader, model connection or payment path."""
from base import *
from accounting import table
from decimal import ROUND_CEILING,ROUND_FLOOR
import math,heapq
def up(x):return str(D(x).quantize(D('.01'),rounding=ROUND_CEILING))
def makespan(n,arms,repeats,pref,post,lanes):
    # Prefix barrier and verification repeat across partitions. One question owns
    # a lane until all of its planned suffix arms are done. Repeat blocks scheduled separately.
    rounds=sum(math.ceil(size/lanes) for size in (320,80))*pref
    control=(math.ceil(n/lanes)+math.ceil(repeats/lanes))*arms*post+math.ceil(80/lanes)*6*post
    return round((rounds+control)/3600,2)
def run():
    stats=read(AUDIT/'financial_audit.json');out=read(AUDIT/'outcomes.json')
    b=stats['blocks'];t=stats['timing']
    windows=read(AUDIT/'window_costs.json')
    usable=min(D(stats['cash']['balance']),D(b['balance_after_est']),D(windows['available_after_model']))
    b={a:windows[a]['accrued'] for a in ('prefix','suffix')}
    sizes=[(120,8,18),(120,10,18),(150,8,18),(150,10,18)]
    offers=[]
    for n,a,repeats in sizes:
        prefixes=320+80;primary=n*a;rep=repeats*a;test=80*6;post=primary+rep+test
        calls=prefixes*8+post*12
        def cost(pc,sc):return D(str(pc))*prefixes+D(str(sc))*post
        budget=cost(b['prefix']['mean'],b['suffix']['mean'])
        p90=cost(b['prefix']['p90'],b['suffix']['p90'])
        prior=cost(max(.42,b['prefix']['p90']),max(.63,b['suffix']['p90']))
        # A contract/limit scenario, not a claim that measured P90 is an upper bound.
        # 10,240 input and 4,096 output at most at 8 and 20 CNY/M, including cache and reasoning.
        units=math.ceil(D('1.05')*calls)
        ceiling=D('.17')*units
        headroom=usable-ceiling
        speed={f'hours_{j}':makespan(n,a,repeats,t['prefix_active']['mean'],t['suffix']['mean'],j) for j in (2,3,4)}
        speed['hours_3_slow']=makespan(n,a,repeats,t['prefix_active']['p90'],t['suffix']['p90'],3)
        speed['hours_3_cushion']=round(speed['hours_3']*1.2,2)
        offers.append(dict(n=n,arms=a,repeats=repeats,stage3_arms=6,prefixes=prefixes,main_blocks=primary,repeat_arms=rep,heldout_arms=test,
            suffix_arms=post,calls=calls,empirical_mean=up(budget),empirical_p90=up(p90),stress_p90=up(prior),retry_slots=units-calls,
            max_cost_per_attempt='0.17',reserve=up(ceiling),fits=headroom>=0,balance_after=str(headroom.quantize(D('.01'),rounding=ROUND_FLOOR)),
            break_even_price=str((usable/units).quantize(D('.0001'),rounding=ROUND_FLOOR)),**speed))
    q=out['prefix']
    calc=dict(available=str(usable),cost_at_limits=str((D(8)*10240+D(20)*4096)/1000000),
       eligibility_projection=320*q['unsolved']/q['n'],domain_projection={k:80*v['eligible']/4 for k,v in q['bydomain'].items()},
       eligible_interval=q['eligible_CI'],rows=offers,not_authorized_to_run=True)
    put(AUDIT/'large_study_plan.json',calc)
    table(AUDIT/'large_study_plan.csv',offers)
    print('conditional limit and budget, no execution')
    for x in offers:print(x)
if __name__=='__main__':run()
