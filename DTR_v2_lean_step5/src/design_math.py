"""Analytic Gate 1 planning calculations only. No generation and no Stage 2 outcomes."""
from common import *
from math import comb,sqrt,ceil,floor
from collections import Counter
import numpy as np
def binmass(n,k,p):
    return comb(n,k)*p**k*(1-p)**(n-k)
def exactp(w,l):
    return min(1.,2*sum(comb(w+l,k) for k in range(min(w,l)+1))/2**(w+l))
def power(n,discord=.3,effect=.10,level=.025):
    require(abs(effect)<=discord<=1 and 0<level<1,'bad sensitivity inputs')
    p=(1+effect/discord)/2
    return sum(binmass(n,d,discord)*sum(binmass(d,w,p) for w in range(d+1) if exactp(w,d-w)<=level)
               for d in range(n+1))
def wilson(s,n,z=1.959963984540054):
    if not n:return [None,None]
    p=s/n;t=1+z*z/n;m=(p+z*z/(2*n))/t;r=z*sqrt(p*(1-p)/n+z*z/(4*n*n))/t
    return [max(0,m-r),min(1,m+r)]
def forecast(qs,prefix_rows,reserve):
    bands={}
    for label in ('A','B','C'):
        ids={q['id'] for q in qs if q['stratum']==label}
        rows=[r for r in prefix_rows if r['id'] in ids]
        n=len(rows);u=sum(1-r['solved'] for r in rows)
        remaining=sum(q['stratum']==label for q in reserve)
        bands[label]=dict(n=n,unsolved=u,available=remaining,projection=remaining*u/n if n else None,interval=wilson(u,n))
    return bands
def budget(ledger,arm_rows,fee_ceiling=250):
    pre=[a['amount_cny'] for a in arm_rows if a['arm']=='prefix']
    branch=[a['amount_cny'] for a in arm_rows if a['arm']!='prefix']
    require(len(branch)>=14,'two full blocks required')
    p90=lambda xs:float(np.quantile(xs,.9))
    cp=ceil(p90(pre)*1.15*100)/100
    ca=ceil(p90(branch)*1.15*100)/100
    unposted=ledger['call_count']-ledger['posted_through']
    gate=ceil(max(ledger['total_with_tail'],ledger['highwater_delta']+.55*unposted)*100-1e-9)/100
    table=[]
    for n in range(24,41):
        nr=ceil(n/4)
        nc=86+10*(n+nr)
        amount=round(gate+86*cp+10*(n+nr)*ca,2)
        table.append(dict(n=n,reps=nr,calls=nc*12,cost=amount,room_to_270=round(270-amount,2),room_to_300=round(300-amount,2),eligible=amount<=fee_ceiling))
    return dict(p90_prefix=p90(pre),p90_arm=p90(branch),plan_prefix=cp,plan_arm=ca,gate=gate,
                affordable=max((x['n'] for x in table if x['eligible']),default=None),scenarios=table)
if __name__=='__main__':
    tab={n:{f'{d:.2f}':round(power(n,.30,d),4) for d in (.10,.15,.20,.25)} for n in [24,28,32,36,40,64,100]}
    print(tab)
    print('p6',exactp(6,0),'p7',exactp(7,0))
    put(ROOT/'analysis/planning_power.json',dict(discordance=.30,alpha=.025,assumption='independent family pairs; exact conditional two-sided McNemar with 0.025 threshold',power=tab))
