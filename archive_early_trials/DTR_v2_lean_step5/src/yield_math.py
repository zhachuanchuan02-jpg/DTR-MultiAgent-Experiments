"""Analytic sensitivity of available *families*. No generated results."""
import math,collections,statistics
from common import *
from design_math import wilson,power,binmass
def tail(v,n0=24):
    return sum(v[n0:])
def convolve(n1,p1,n2,p2):
    x=[0.]*(1+n1+n2)
    for j in range(n1+1):
        for k in range(n2+1):
            x[j+k]+=binmass(n1,j,p1)*binmass(n2,k,p2)
    require(abs(sum(x)-1)<1e-10,'normalization')
    return x
def other_power(n,d=.30,eff=.1,level=.025):
    # Independently enumerate W/L/T under a trinomial distribution.
    x=0
    for w in range(n+1):
        for l in range(n-w+1):
            m=w+l
            p=min(1,2*sum(math.comb(m,j) for j in range(min(w,l)+1))/(2**m))
            if p<=level:
                x+=math.comb(n,w)*math.comb(n-w,l)*((d+eff)/2)**w*((d-eff)/2)**l*(1-d)**(n-m)
    return x
def run():
    cal=read(ROOT/'data/calibration.json')
    other=read(ROOT/'data/held_out.json')
    summary={s['id']:s for s in read(ROOT/'analysis/metrics.json') if s['arm']=='prefix'}
    require(set(summary)=={q['id'] for q in cal},'root sample')
    strata={}
    for level in ['all','A','B','C']:
        for origin in ['all','M','F']:
            key=level+'_'+origin
            def match(q):
                return (level=='all' or q['stratum']==level) and (origin=='all' or q['id'].startswith(origin))
            ids=[q['id'] for q in cal if match(q)]
            reserve=sum(match(q) for q in other)
            u=sum(1-summary[i]['solved'] for i in ids);n=len(ids)
            strata[key]=dict(n=n,unsolved=u,reserve=reserve,projection=reserve*u/n,interval=wilson(u,n))
    cc=strata['C_all']
    p=cc['unsolved']/cc['n'];n=cc['reserve']
    b=strata['B_all']['reserve']
    ys=[]
    for total in [n,n+11,n+16,n+20]:
        for count,ub in [(b,0.),(b,.1),(b,.15),(31,.1)]:
            dist=convolve(total,p,count,ub)
            ys.append(dict(C=total,prob_C=p,B=count,prob_B=ub,mean=total*p+count*ub,
                           ge24=tail(dist,24),ge28=tail(dist,28),ge32=tail(dist,32)))
    x0=sum(strata[s+'_all']['projection'] for s in 'ABC')
    x1=sum(strata[s+'_'+o]['projection'] for s in 'ABC' for o in 'MF')
    cv={str(n):round(other_power(n),8) for n in (24,28,32,36,40)}
    require(max(abs(cv[str(n)]-power(n)) for n in (24,28,32,36,40))<1e-7,'planning power')
    results=dict(strata=strata,difficulty_projection=x0,difficulty_source_projection=x1,scenarios=ys,
                 planning_power_check=cv,B_rate_for_expected_24=(24-n*p)/b,
                 C_needed_if_B_zero=math.ceil(24/p),C_80pct_if_B_zero=next(m for m in range(n,120) if tail(convolve(m,p,0,0))>=.8))
    put(ROOT/'analysis/enrollment.json',results)
    print('difficulty and source',x0,x1,'C layers for 24 at 80% heuristic',results['C_80pct_if_B_zero'])
    print('plug-in only',[(v['C'],v['B'],v['prob_B'],round(v['mean'],2),round(v['ge24'],4)) for v in ys[:4]])
    print('single-comparison planning power',cv)
    return results
if __name__=='__main__':run()
