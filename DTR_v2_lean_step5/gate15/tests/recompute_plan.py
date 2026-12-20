"""Check the proposal from first principles. Local read only, requires a terminal lock."""
import csv,json,math
from decimal import Decimal as D, ROUND_CEILING
from pathlib import Path
from functools import lru_cache
R=Path(__file__).resolve().parents[1]
def read(name):return json.loads((R/'analysis'/name).read_bytes())
def quant(y,p):
    y=sorted(y)
    s=(len(y)-1)*p;i=int(s);a=s-i
    return y[i]+a*(y[min(i+1,len(y)-1)]-y[i])
def rising(x,i):return math.prod(x+t for t in range(i))
@lru_cache(None)
def pmf(n,success,fail):
    a=success+.5;b=fail+.5
    # Recurrence avoids large rising factorials.
    dist=[math.prod((b+t)/(a+b+t) for t in range(n))]
    for k in range(n):dist.append(dist[-1]*(n-k)*(a+k)/((k+1)*(n-k-1+b)))
    assert abs(sum(dist)-1)<1e-8
    return dist
def mass(q,goal,c,b):
    x=pmf(5*q,c,5-c);y=pmf(3*q,b,3-b)
    return sum(z*sum(y[max(goal-j,0):]) for j,z in enumerate(x))
@lru_cache(None)
def power(n,net):
    # Direct three-category enumeration over discordant wins/losses and ties.
    a=(.3+net)/2;b=(.3-net)/2
    ans=0
    for w in range(n+1):
        for l in range(n-w+1):
            p=sum(math.comb(w+l,k) for k in range(l+1))/2**(w+l)
            if p<=.05:ans+=math.comb(n,w)*math.comb(n-w,l)*a**w*b**l*.7**(n-w-l)
    return ans
def main():
    assert __debug__ and (R.parent/'GATE1_5_CLOSED').exists()
    plan=read('planning.json');c,b=[plan['unsolved_by_stratum'][s] for s in ('C_of_5','Bplus_of_3')]
    with (R/'analysis'/'cost_by_arm.csv').open() as f:cost=list(csv.DictReader(f))
    for price in ['fee','fee_direct_only']:
        for k,v in plan[price].items():
            y=[D(s['amount_cny']) for s in cost if (price=='fee' or s['basis']=='matched meter boundaries') and
               (k=='all' or k=='pre' and s['arm']=='prefix' or k=='post' and s['arm']!='prefix' or k==s['arm'])]
            for field,expect in dict(mean=sum(y)/len(y),median=quant(y,D('.5')),p90=quant(y,D('.9'))).items():
                assert abs(float(expect)-v[field])<1e-9
            assert D(str(v['unit']))==quant(y,D('.9')).quantize(D('.01'),rounding=ROUND_CEILING)
    tested=0
    for r in plan['comparison']:
        q=r['groups'];n=r['n']
        expect=mass(q,n,c,b)
        assert abs(expect-r['pred'])<1e-9 and expect>=.85 and mass(q-1,n,c,b)<.85
        assert 8*q==r['m']==r['reuse']+r['add_C']+r['add_Bplus']
        assert r['b']==(n+3)//4
        arms=(8 if r['scheme']=='B' else 6)*(n+r['b'])+2*r['supplement']
        assert arms==r['arms'] and r['calls']==12*(arms+8*q)
        planned=D(str(r['gate']))+D(str(plan['fee']['pre']['unit']))*8*q+D(str(plan['fee']['post']['unit']))*arms
        assert planned==D(str(r['cumulative_p90']))
        assert abs(power(n,.10)-r['p10'])<1e-9 and abs(power(n,.20)-r['p20'])<1e-9
        tested+=1
    assert tested==34 and not plan['approved']
    print('Design check',tested,'B/C scenarios. All unit prices, enrollment probabilities, marginal powers and totals agree.')
if __name__=='__main__':main()
