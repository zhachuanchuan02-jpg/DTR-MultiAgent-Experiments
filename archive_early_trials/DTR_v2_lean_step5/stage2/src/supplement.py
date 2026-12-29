"""Post-closure descriptive diagnostics. No additional confirmatory endpoints."""
from common import *
from tables import write_csv,table
from prior import guard
import math, numpy as np
from collections import Counter,defaultdict
from scipy.stats import binom
A=ROOT/'analysis';D=ROOT/'data'
ARMS=['on0','on1','on2','on3','on4','off0','off2','off4']
def sample(v,r,draws):
    v=np.array(v,dtype=float);r=np.array(r,dtype=float)
    x=draws@(v.astype(float));y=draws@r
    return np.divide(x,y,where=y>0,out=np.full_like(x,np.nan))
def calc():
    guard()
    score=read(A/'event_score.json');ss=score['seats'];rr={(r['q'],r['arm']):r for r in score['runs']}
    assignments=read(D/'selected.json');qs=[x['id']for x in assignments];n=len(qs)
    words={q['id']:q['family']for q in read(D/'pool.json')}
    cli=read(A/'Stage2Audit.json')['items']
    byrun=defaultdict(list)
    for ev in cli:
        q,a,t,i,b=ev['event'].split('_')
        if a=='prefix':continue
        if b=='full':
            byrun[q,a].append((int(t),int(i),[w for w in ev['semantic'] if int(w[1])>3 and w[2]!=i]))
    rows=[];first=[];events=[]
    for q in qs:
        s=next(x for x in assignments if x['id']==q)
        field=dict(id=q,domain=s['domain'],family=words[q],half_mask=sorted(s['mask_order'][:2]),roles=s['roles'])
        for a in ARMS+['r'+v for v in ARMS]:
            if (q,a)not in rr:continue
            c=rr[q,a];path=ROOT/'logs/runs'/q/(a+'.json')
            raw=read(path)['events']
            proofs=sorted(byrun[q,a])
            assert (0 if not proofs else proofs[0][0])==c['first']
            assert int(bool(proofs))==c['solved']
            assert [int(any(k==i for t,k,g in proofs))for i in [1,2,3,4]]==c['z']
            for e in raw:
                if not e['verified']:continue
                i=e['seat'];t=e['round']
                links=[k for k in e['full']['semantic'] if int(k[1])>=4 and int(k[2])!=i]
                assert (t,i,links)in proofs
                if links:events.append(dict(q=q,arm=a,round=t,seat=i,first_round=int(t==c['first']),new_direct=links))
            if proofs:
                wins=[(i,v)for t,i,v in proofs if t==c['first']]
                for i,g in wins:
                    role=s['roles'][i-1]
                    first.append(dict(q=q,arm=a,round=c['first'],seat=i,role=role,tie=len(wins),credit=1/len(wins),
                           new_peer_count=len(g),retained=int(i not in c['mask'])))
            field[a]=c['solved']
        rows.append(field)
    write_csv(A/'family_outcomes.csv',rows,list(rows[0])+[k for k in rows[1]if k not in rows[0]])
    write_csv(A/'first_solves.csv',first)
    write_csv(A/'new_card_dependencies.csv',events)
    splits={'main':ARMS,'main_on':ARMS[:5],'main_off':ARMS[5:],'redraw':['r'+k for k in ARMS],'on2':['on2']}
    tally={}
    for name,arms in splits.items():
        t=[x for x in first if x['arm']in arms];u=[x for x in events if x['arm']in arms]
        units=sum(rr[q,a]['solved']for q,a in rr if a in arms)
        assert abs(sum(x['credit']for x in t)-units)<1e-8
        tally[name]=dict(solved=units,joint=len(t),new_peer_proofs=len(u),
                 new_peer_first_arms=len({(x['q'],x['arm'])for x in u if x['first_round']}),
                 new_peer_any_arms=len({(x['q'],x['arm'])for x in u}),
                 new_peer_families=len({x['q']for x in u}),
                 **{k:[sum(x['credit']for x in t if x[k]==j)for j in range(1,5)] for k in ['seat','role']})
    I=np.random.default_rng(20261214).integers(0,n,(20000,n))
    weights=np.array([np.bincount(i,minlength=n)for i in I],float)
    s0=read(A/'statistics_a.json')['dist']
    aux={}
    def dx(key,left,right):
        l,L=map(np.asarray,zip(*left));r,R=map(np.asarray,zip(*right))
        val=np.mean(l)/np.mean(L)-np.mean(r)/np.mean(R)
        v1=sample(l,L,weights)-sample(r,R,weights)
        v2=l[I].sum(1)/L[I].sum(1)-r[I].sum(1)/R[I].sum(1)
        assert np.allclose(v1,v2,equal_nan=True,atol=1e-12)
        lo,hi=np.nanquantile(v1,[.025,.975])
        aux[key]=dict(mean=float(val),lo=float(lo),hi=float(hi))
    for a in ('on1','on2','on3','off2'):
        def outcome(flag,extra=None):
            z=[]
            for q in qs:
                guys=[t for t in ss if t['q']==q and t['arm']==a and t['reset']==flag]
                top=sum(x[extra[0]if extra else'y']for x in guys)
                bot=sum(x[extra[1]]for x in guys)if extra else len(guys)
                z.append((top,bot))
            return z
        t=('route_cont','route_comparable')
        dx(a+'.continuity',outcome(0,t),outcome(1,t))
        dx(a+'.success',outcome(0),outcome(1))
        assert all(abs(x-s0[a+'.kept_minus_reset.y'][k])<1e-12 for k,x in aux[a+'.success'].items())
    for col,div in [('err_hits',12),('same',18),('facts',12),('diversity_sum',3),('tactics',1)]:
        for end in ['on0','on4','off2']:
            dx('on2-'+end+'.'+col,[(rr[q,'on2'][col],div)for q in qs],[(rr[q,end][col],div)for q in qs])
    decision=[x for x in table(A/'prior/decisions.csv')if x['draw']=='main']
    assert [x['q']for x in decision]==qs
    def inp(trigger):
        return [(int(x['half'])-int(x['keep']),1)if int(x['trigger'])==trigger else (0,0)for x in decision]
    dx('trigger-vs-others',inp(1),inp(0))
    trig=aux['trigger-vs-others']
    wp=np.array([float(x['weight'])for x in decision])/6
    hit=np.array([int(x['half']) for x in decision])
    zlo=wp@hit/n;zhi=1-wp@(1-hit)/n
    # Conditional on the observed combination only. The missing masks have bounded binary outcomes.
    sharp=dict(coverage=float(wp.mean()),min=float(zlo),max=float(zhi),baseline=float(hit.mean()))
    put(A/'supplement.json',dict(status='exploratory',first=tally,extra=aux,missing_masks=sharp,bootstrap=20000))
def power():
    # Illustrative planning values. Exact non-randomized tests, not an observed-power calculation.
    m=np.arange(1001)
    # A one-sided conditional size must be strictly less than 0.05.
    lim=binom.ppf(.95,m,.5)+1
    for i in range(1001):
        def num(j):return sum(math.comb(i,w)for w in range(j,i+1))
        r=int(lim[i]); assert 20*num(r)<2**i and 20*num(r-1)>=2**i
    data=[]
    for c,delta in [(.2,.05),(.2,.08),(.2,.1),(.3,.08)]:
        p=(c+delta)/(2*c)
        cond=binom.sf(lim-1,m,p)
        prob=np.array([binom.pmf(m[:i+1],i,c)@cond[:i+1]for i in range(1,1001)])
        # For each endpoint, at least 90% gives a joint lower bound of 80%.
        for n in [36,int(np.argmax(prob>=.90)+1)]:
            if n!=36:assert prob[n-1]>=.90 and max(prob[:n-1])<.90
            val=0
            for z in range(n+1):
                weight=math.comb(n,z)*c**z*(1-c)**(n-z)
                if weight>1e-18:
                    val+=weight*math.fsum(math.comb(z,j)*p**j*(1-p)**(z-j)for j in range(int(lim[z]),z+1))
            assert abs(val-prob[n-1])<1e-10
            data.append(dict(discordance=c,difference=delta,n=n,one_endpoint=float(prob[n-1]),
                both_lower_bound=float(max(0,2*prob[n-1]-1))))
    write_csv(A/'planning_scenarios.csv',data)
if __name__=='__main__':calc();power()
