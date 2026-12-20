"""Offline mathematical sensitivity calculations, no model observations. Python >=3.10 with NumPy and SciPy.
python checks/planning.py OUTDIR
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import product,combinations
from math import comb
import csv,sys,statistics as st
import numpy as np
from scipy.stats import binom
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'design'))
from make_plan import plan, recompose, aggregate, SUBSETS
OUT=Path(sys.argv[1]);OUT.mkdir(exist_ok=True,parents=True)
def verify(ok,detail):
    if not ok: raise ValueError(detail)
def csvout(file,rows):
    with (OUT/file).open("w",newline="",encoding="utf8") as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def kprod(vals):
    y=F(1)
    for v in vals:y*=v
    return y
def finite():
    for k in range(5):
        by_combinations=sorted(sum(1<<i for i in t) for t in combinations(range(4),k))
        verify(by_combinations==list(SUBSETS[k]),"mask coverage")
    yy=list(product((0,1),repeat=4))
    for y0,y4 in product(yy,repeat=2):
        actual=recompose(y0,y4)
        for k in range(5):
            n_f=0
            for t in combinations(range(4),k):
                ind=int(sum(y4[i] if i in t else y0[i] for i in range(4))>0)
                verify(actual[sum(2**j for j in t)]==ind,"recomposition")
                n_f+=ind
            verify(abs(n_f/comb(4,k)-aggregate(actual)[k])<1e-14,"means")
    # Proposition 6. Conditional extremes by endpoint outcomes. All 2^8 paired
    # seat vectors. Exhaustive uniform masks, compared to a closed form.
    possible={}
    for a,b in product(yy,repeat=2):
        i,j=sum(a),sum(b); shared=any(x and y for x,y in zip(a,b))
        for k in (1,2,3):
            q=F(sum(recompose(a,b)[m] for m in SUBSETS[k]),comb(4,k))
            failure=F(0) if shared or not 0<=k-i<=4-i-j else F(comb(4-i-j,k-i),comb(4,k))
            verify(1-q==failure,'exact subcube probability')
            possible.setdefault((int(i>0),int(j>0),k),[]).append(q)
    for (p,r,k),values in possible.items():
        lower=(1-F(k,4))*p+F(k,4)*r-F(k*(4-k),12)*p*r
        upper=p+r-p*r
        verify(min(values)==lower and max(values)==upper,'sharp endpoint envelope')
    print('Endpoint envelope: 768 exact conditional probabilities and 12 attainable extrema pairs.')
    grid=(F(0),F(1,2),F(1));count=0
    # No roots or floating tolerances for AM-GM. Rational fourth powers cover zero endpoints.
    for v in product(grid,repeat=8):
        f=[sum(kprod(v[4*(m>>i&1)+i] for i in range(4)) for m in SUBSETS[k])/comb(4,k) for k in range(5)]
        for k in range(1,4):
            verify(f[k]**4>=f[0]**(4-k)*f[4]**k,'AM-GM');count+=1
    a,b=F(1,5),F(4,5)
    rows=[]
    for k in range(5):
        u=1-a**(4-k)*b**k;v=1-a**k*b**(4-k)
        rows.append(dict(k=k,old_better=float(u),reset_better=float(v),mixture=float((u+v)/2),
            two_inputs=float((1-F(1,2)**(4-k))*(1-F(1,2)**k))))
    verify(rows[2]['mixture']==.9744 and rows[0]['mixture']==.7944,'mixture example')
    csvout('theory_examples.csv',rows)
    grid=[F(j,4) for j in range(5)]
    def curve(n,u,v,l,h,c):
        return [(1-(1-l)*u**(n-k))*(h if k==0 else 1-(1-h)*(c*v+(1-c)*v**k)) for k in range(n+1)]
    lines=0
    for n,u,v,l,h in product(range(2,9),grid[1:-1],grid[1:-1],grid[:-1],grid[:-1]):
        q=curve(n,u,v,l,h,0)
        gaps=[y-x for x,y in zip(q,q[1:])]
        verify(all(a>b for a,b in zip(gaps,gaps[1:])),'strict differences')
        verify((max(q[1:-1])>max(q[0],q[-1]))==(gaps[0]>0>gaps[-1]),'interior criterion')
        best=lambda z:z.index(max(z))
        ks=[best(curve(n,u,v,l,h,c)) for c in grid]
        verify(ks==sorted(ks,reverse=True),'common shock order')
        verify(best(curve(n,u,v,l+F(1,4),h,0))>=best(q),'knowledge order')
        verify(best(curve(n,u,v,l,h+F(1,4),0))<=best(q),'alternative order');lines+=1
    print('Exact checks:',len(yy)**2*16,'mask outcomes;',count,'AM-GM inequalities;',lines,'independent-supply parameter tuples.')
def power():
    alpha=.05/3; m=np.arange(0,5001)
    cv=binom.isf(alpha,m,.5)
    verify(np.all(binom.sf(cv,m,.5)<=alpha+1e-13),'binomial cutoff upper bound')
    verify(np.all(binom.sf(cv-1,m,.5)>alpha-1e-13),'binomial cutoff minimality')
    rows=[]
    for d in (.2,.3,.4,.5):
        for delta in (.05,.08,.10):
            p=.5+delta/(2*d)
            rej=binom.sf(cv,m,p)
            def pow_one(n):
                pm=binom.pmf(m[:n+1],n,d)
                verify(abs(np.sum(pm)-1.)<1e-10,'discordance mass')
                return float(np.dot(pm,rej[:n+1]))
            first=next(n for n in range(10,5001,10) if pow_one(n)>=.9)
            q=pow_one(600)
            rows.append(dict(discordance=d,risk_difference=delta,alpha_per_contrast=round(alpha,12),
                         n_grid_step_10=first,power_at_grid=round(pow_one(first),7),
                         power_one_48=round(pow_one(48),7),power_one_200=round(pow_one(200),7),
                         power_one_600=round(q,7),both_lower_600=round(max(0,2*q-1),7)))
    # A second finite calculation via elementary integer tails, not calls to a distribution library.
    for n in [16,48,200,600]:
        s=0.
        for j in range(n+1):
            if binom.sf(cv[j],j,.5)>alpha+1e-12: raise ValueError('invalid cutoff')
            # exact binomial numerator on successes under the null
            cutoff=int(cv[j])+1
            nr=sum(comb(j,k) for k in range(cutoff,j+1))
            verify(60*nr<=2**j and 60*(nr+comb(j,cutoff-1))>2**j,'exact size')
            p=19/30
            s+=comb(n,j)*.3**j*.7**(n-j)*sum(comb(j,k)*p**k*(1-p)**(j-k) for k in range(cutoff,j+1))
        verify(abs(s-np.dot(binom.pmf(m[:n+1],n,.3),binom.sf(cv[:n+1],m[:n+1],19/30)))<1e-10,'independent power')
    csvout('power.csv',rows)
    print('Power scenarios:',len(rows),'Exact null cutoffs checked through 600.')
def costs():
    # No early termination. One block = 3 synchronous rounds x 4 slots.
    defs=[('tiny','tiny',4,2,0,0,1),('phase0','P0',12,6,0,0,1),('pilot','P1',96,48,8,0,1),
          ('main_core','P2',1200,600,0,0,1),('main_lean','P2',1200,600,0,120,1),
          ('replication_code','P2',1055,600,0,0,1),('full_2x2','P2',4510,2400,0,240,4)]
    rows=[]
    for label,ph,screen,n,dense,bridge,cells in defs:
        b0=len(plan('count',ph));bd=len(plan('count',ph,dense=True))-b0;bv=len(plan('count',ph,bridge=True))-b0
        branches=b0*n+dense*bd+bridge*bv;calls=12*(screen+branches)
        for scenario,a,b,u,v,t in [('base',2200,420,1000,40,1),('fast',2200,420,2000,80,.5),
                                   ('slow',2200,420,500,20,3),('cap',4096,1024,1000,40,15)]:
            h=calls*(a/u+b/v+t)/3600
            rows.append(dict(scope=label,scenario=scenario,cells=cells,screen_cap=screen,eligible=n,
                             post_branches=branches,calls=calls,max_checks=calls,in_tokens=a*calls,out_tokens=b*calls,
                             prefill_per_s=u,decode_per_s=v,tool_s=t,serial_hours=round(h,3),
                             usd_at_1p09=round(h*1.09,2)))
    verify([r['calls'] for r in rows if r['scenario']=='base']==[240,1944,12576,100800,108000,99060,414120],'budget reconciliation')
    csvout('costs.csv',rows)
    print('Billing scenarios:',len(rows),'Not observed runtime or spend.')
if __name__=='__main__':finite();power();costs()
