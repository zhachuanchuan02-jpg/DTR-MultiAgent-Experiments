"""Paired comparison on 150 primary and 15 fully observed repeats.
No substitute for the 18-repeat planned analysis. Results stay blinded in the public summary.
"""
from recovery_statistics import *
from fractions import Fraction
def first(sel,reps):
    sets=[{},{}];angles={};ids=sel['selected']
    for level,who in enumerate([ids,reps]):
        prefix='rep_' if level else ''
        totals=defaultdict(Counter)
        for p in who:
            row={};u={}
            for arm in ARMS:
                unit=block(p,prefix+arm);score=[int(any(e['verified'] for e in unit['events'] if e['seat']==i)) for i in S]
                y=int(unit['solved']);require(y==max(score),'seat score')
                u[arm]=dict(mask=''.join(map(str,unit['reset'])),solved=y,z=score)
                row[arm]=y
            sets[level][p]=row
            for c in MID:totals[c].update(a.measures(u,'',c))
        for arm,t in totals.items():
            angles[prefix+arm]=dict(t,n=len(who),S_keep=t['S']/t['hold'])
    y,t=sets
    family={p:{c:y[p][c]+t.get(p,y[p])[c] for c in ARMS} for p in ids}
    out=dict(mechanism=angles,main={c:sum(y[p][c] for p in ids) for c in ARMS},flip={})
    out['distribution']=[sum(sum(y[p].values())==u for p in ids) for u in range(11)]
    for c in ARMS:
        up,dn,eq,_,_=a.exact_stat([t[p][c]-y[p][c] for p in reps])
        out['flip'][c]=dict(up=up,down=dn,same=eq,flip=up+dn,first=sum(y[p][c] for p in reps),second=sum(t[p][c] for p in reps),
                           averaged_twice=sum(family[p][c] for p in ids))
    out['exact']={j:a.exact_stat([y[p]['on2']-y[p]['on'+j] for p in ids]) for j in '04'}
    out['primary']=max(x[3] for x in out['exact'].values())
    n=len(ids);draw=np.random.Generator(np.random.PCG64(20261215)).integers(0,n,size=(20000,n))
    def boot(x,scale):
        v=np.array(x,dtype=np.int64);val=int(v.sum());samples=v[draw].sum(axis=1)
        lo,hi=a.percentile(samples/(scale*n))
        return dict(estimate=val/(scale*n),lo=lo,hi=hi,constant=int(samples.min()==samples.max()),
                    p=(1+int((abs(samples-val)>=abs(val)).sum()))/20001)
    for label,rows1,scale in (('gamma',y,1),('gamma_avg',family,2)):
        contrasts={}
        for k in '123':
            for j in '04':
                contrasts[k+j]=boot([row['on'+k]-row['on'+j]-row['off'+k]+row['off'+j] for row in (rows1[p] for p in ids)],scale)
        mx=0
        for rank,k in enumerate(sorted(contrasts,key=lambda v:(contrasts[v]['p'],v))):
            mx=max(mx,min(1.,contrasts[k]['p']*(6-rank)));contrasts[k]['holm']=mx
        out[label]=contrasts
    out['primary_avg']={j:boot([family[p]['on2']-family[p]['on'+j] for p in ids],2) for j in '04'}
    return out
def second(sel,reps,cert):
    ids=sel['selected'];n=len(ids);out={'flip':{},'mechanism':{}}
    for i,cohort in enumerate([ids,reps]):
        prefix=['','rep_'][i];seats=np.zeros((len(cohort),10,4),dtype=np.int64)
        for x,p in enumerate(cohort):
            for y,arm in enumerate(ARMS):
                for j in S:
                    seats[x,y,j-1]=int(any(f'{p}.{prefix}{arm}.{r}{j}.full' in cert for r in (3,4,5)))
        result=seats.max(axis=2)
        if i:first_rep=result
        else:base=result
        for c in MID:
            t=ARMS.index(c);k=t%5;keep=np.array([[j not in sel['allocation'][p]['mask_order'][:k] for j in S] for p in cohort])
            z0,z4=seats[:,t-k,:],seats[:,t-k+4,:]
            before,after,now=result[:,t-k],result[:,t-k+4],result[:,t]
            delta=(seats[:,t,:]-z0)[keep]
            composite=np.where(keep,z0,z4).max(axis=1)
            direct=now-composite;union=now-np.maximum(before,after)
            count=lambda v:int(np.sum(v))
            out['mechanism'][prefix+c]=dict(hold=len(delta),S=count(delta),S_keep=count(delta)/len(delta),
                Splus=count(delta>0),Sminus=count(delta<0),R=count(union>0),L=count(union<0),bothfail=count(before+after==0),
                bothwin=count(before+after==2),C=count(composite),comp0=count(composite-before),comp4=count(composite-after),net=count(direct),
                gain=count(direct>0),harm=count(direct<0),d0=count(now-before),d4=count(now-after),n=len(cohort))
    index0=[ids.index(p) for p in reps];U=base[index0];V=first_rep
    twice=2*base;twice[index0]=U+V
    out['main']=dict(zip(ARMS,map(int,base.sum(axis=0))))
    out['distribution']=np.bincount(base.sum(axis=1),minlength=11).tolist()
    for k,arm in enumerate(ARMS):
        u,v=U[:,k],V[:,k]
        out['flip'][arm]=dict(up=int((u<v).sum()),down=int((u>v).sum()),same=int((u==v).sum()),flip=int((u!=v).sum()),
                  averaged_twice=int(twice[:,k].sum()),first=int(u.sum()),second=int(v.sum()))
    out['exact']={str(j):b.exact(base[:,2]-base[:,j]) for j in (0,4)}
    out['primary']=max(out['exact'][j][3] for j in '04')
    resample=np.random.default_rng(20261215).choice(n,(20000,n))
    counts=np.stack([np.bincount(w,minlength=n) for w in resample])
    def boot(v,scale):
        ref=int(v.sum());w=counts@v
        lo,hi=np.percentile(w/(n*scale),[2.5,97.5]);tail=(w<=ref-abs(ref))|(w>=ref+abs(ref))
        return dict(estimate=ref/(n*scale),lo=float(lo),hi=float(hi),p=(1+int(tail.sum()))/20001,constant=int(np.ptp(w)==0))
    for key,array,d in [('gamma',base,1),('gamma_avg',twice,2)]:
        communication=array[:,:5]-array[:,5:]
        contrasts={str(k)+str(j):boot(communication[:,k]-communication[:,j],d) for k in (1,2,3) for j in (0,4)}
        order=sorted(contrasts,key=lambda k:contrasts[k]['p'])
        adj=np.minimum(1,np.maximum.accumulate(np.arange(6,0,-1)*np.array([contrasts[k]['p'] for k in order])))
        for k,p in zip(order,adj):contrasts[k]['holm']=float(p)
        out[key]=contrasts
    out['primary_avg']={str(j):boot(twice[:,2]-twice[:,j],2) for j in (0,4)}
    return out
def run(fresh):
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'not temporary')
    s,prev,r=cohorts();left=first(s,r);right=second(s,r,wins(fresh))
    n=compare_exact(left,right)
    archive=read(ANA/'DualStatistics.json')['main']
    for k in ['distribution','gamma','primary','exact']:
        require(archive[k]==left[k],'primary drift')
    for c in MID:require(archive['mechanism'][c]==left['mechanism'][c],'decomposition drift')
    for c in ARMS:require(archive['curves']['main/'+c+'/full']['solved']==left['main'][c],'curve drift')
    paired=sum(x['flip'] for x in left['flip'].values());hist=left['distribution']
    public=dict(status='PARTIAL',gate=False,fresh_certificates=fresh,method='block events vs certificate tags',
        primary=len(s['selected']),repeats=len(r),missing_families=sorted(set(s['repeated'])-set(r)),arm_pairs=10*len(r),all_flips=paired,
        comparisons=n,disagreements=0,draws=20000,seed=20261215,holm=6,dose_rows=10,primary_dead=hist[0],primary_mixed=sum(hist[1:-1]),
        primary_unanimous=hist[-1],first_sha=sha(left),second_sha=sha(right),ordinal_release=False)
    require(public['first_sha']==public['second_sha'],'non-identical outcomes')
    if fresh:put(OUT/'OutcomesPartial.json',public)
    print('No arm rankings released. Repeated families',len(r),'paired outcome fields',n,'differences',0,'fresh',fresh)
if __name__=='__main__':run('--preview' not in sys.argv)
