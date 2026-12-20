"""Option B. Execute with ./py option_b/compute.py inside main_step5. Offline table calculations only."""
import sys,os
def offline(ev,args):
    if ev.startswith('socket.') or ev in ['subprocess.Popen','os.system','os.posix_spawn']:raise RuntimeError('offline only')
sys.addaudithook(offline)
from pathlib import Path as P
import csv,json,hashlib,math,statistics
from collections import Counter,defaultdict
from decimal import Decimal as D
import numpy as np
B=P('option_b');T=B/'tables';R=P('recovery_22482');H=R/'reproduced_22214/analysis';U=R/'candidate_rebuilt'
def read(p):return json.loads(P(p).read_text())
def rows(p):
    with P(p).open() as f:return list(csv.DictReader(f))
def sha(data):return hashlib.sha256(data).hexdigest()
def sig(z):return sha(json.dumps(z,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode())
def dump(p,z):p.write_text(json.dumps(z,sort_keys=True,ensure_ascii=False,indent=1,allow_nan=False)+'\n')
def table(n,a):
    with (T/(n+'.csv')).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=a[0].keys());w.writeheader();w.writerows(a)
assert not (P('MAIN_STEP5_CLOSED').exists() or P('evidence/inference_complete.json').exists())
assert P('DISPATCH_STOPPED').is_file() and sha((R/'SHA256SUMS').read_bytes())=='8ef27056b8722dcf6e48bb72a024242df487544d1d77aa79782b3b3847500bdc'
idx={line[66:]:line[:64] for line in (R/'SHA256SUMS').read_text().splitlines()}
for key in ('../MAIN_STEP5_REPORT.md','../STAGE3_PRIOR_PLAN.md'):
    assert sha((B/'previous'/P(key).name).read_bytes())==idx[key]
assert sha(P('DISPATCH_STOPPED').read_bytes())==idx['DISPATCH_STOPPED']
scope='150/150 primary + 15/18 complete repeats (Option B user-approved unblinding)'
plan=read('data/selection.json');ids=plan['selected']
A=[g+str(k) for g in ['on','off'] for k in range(5)]
reps=[p for p in plan['repeated'] if all((P('data/blocks')/p/('rep_'+a+'.json')).is_file() for a in A)]
assert len(set(ids))==150 and len(reps)==15 and set(plan['repeated'])-set(reps)=={'M147','M217','M293'}
old=read('analysis/DualStatistics.json')['main'];K=read(R/'audit/knowledgeA.json')
assert K==read(R/'audit/knowledgeB.json')
assert old==read(R/'reproduced_22214/statsA.json')==read(R/'reproduced_22214/statsB.json')
with (R/'audit/certified.jsonl').open() as f:
    cert={json.loads(x)['tag'] for x in f}
assert len(cert)==11679
z={};mat=[];first={};winners=[]
for grp,ps,pre in [('primary',ids,''),('repeat',reps,'rep_')]:
    for p in ps:
        row={}
        for a in A:
            arm=pre+a
            v=read(P('data/blocks')/p/(arm+'.json'));events=v['events']
            assert len(events)==12 and v['origin']==plan['origins'][p]
            assert sorted(v['reset'])==sorted(plan['allocation'][p]['mask_order'][:int(a[-1])])
            u=np.zeros((3,4),dtype=int)
            for e in events:
                r,i=e['round'],e['seat']
                flag=f'{p}.{arm}.{r}{i}.full' in cert
                assert flag==e['verified']
                u[r-3,i-1]=flag
            assert len({(e['round'],e['seat']) for e in events})==12 and bool(u.max())==v['solved']
            z[p,arm]=u;row[a]=int(u.max());winners.append(u.sum())
            first[p,arm]=int(u.max(axis=1).argmax()+1) if u.max() else 0
        mat.append(dict(p=p,group=grp,**row,wins=sum(row.values())))
table('outcomes',mat)
Y=np.array([[r[a] for a in A] for r in mat[:150]])
V=np.array([[r[a] for a in A] for r in mat[150:]])
assert Y.shape==(150,10) and V.shape==(15,10)
ix=[ids.index(p) for p in reps];W=Y[ix];twice=2*Y;twice[ix]=W+V
n=len(ids);rng=np.random.Generator(np.random.PCG64(20261215));draw=rng.integers(0,n,(20000,n))
def boot(x,d=1):
    total=int(x.sum());u=x[draw].sum(axis=1)
    lo,hi=np.quantile(u/(n*d),[.025,.975])
    return dict(estimate=total/(n*d),lo=float(lo),hi=float(hi),constant=int(u.min()==u.max()),p=(1+int((abs(u-total)>=abs(total)).sum()))/20001)
def ci(x,d=1):
    a=boot(x,d);return {s:a[s] for s in ('estimate','lo','hi')}
def test(x):
    w=int((x==1).sum());l=int((x==-1).sum());m=w+l
    def tail(i):return sum(math.comb(m,j) for j in range(i,m+1))/2**m
    return [w,l,n-m,tail(w),min(1,2*min(tail(w),tail(l)))]
def gamma(M,div):
    d=M[:,:5]-M[:,5:];t={str(i)+str(j):boot(d[:,i]-d[:,j],div) for i in [1,2,3] for j in (0,4)}
    mx=0.
    for rank,k in enumerate(sorted(t,key=lambda k:(t[k]['p'],k))):
        mx=max(mx,min(1.,t[k]['p']*(6-rank)));t[k]['holm']=mx
    return t
G=gamma(Y,1);GA=gamma(twice,2)
assert G==old['gamma']
exact={str(j):test(Y[:,2]-Y[:,j]) for j in [0,4]};assert exact==old['exact']
primary=max(r[3] for r in exact.values());assert primary==old['primary']
def pairs(i,j):
    x=Y[:,i]-Y[:,j];return dict(arm=A[i],ref=A[j],plus=int((x>0).sum()),minus=int((x<0).sum()),**ci(x))
paired=[pairs(i,j) for i in range(10) for j in range(10)]
table('paired',paired)
com=[pairs(i,i+5) for i in range(5)]
commmean=ci((Y[:,:5]-Y[:,5:]).sum(axis=1),5)
table('interactions',[dict(view=label,contrast=k,**r) for label,g in [('primary',G),('family_sensitivity',GA)] for k,r in g.items()])
m={};spill=[];flip={}
for pre,ps in [('',ids),('rep_',reps)]:
    for a in A:
        k=int(a[-1])
        if k in (0,4):continue
        c=Counter();ss=[]
        for p in ps:
            base,now,full=[z[p,pre+a[:-1]+t].max(axis=0) for t in ('0',str(k),'4')]
            mask=np.array([i in plan['allocation'][p]['mask_order'][:k] for i in range(1,5)])
            vals=(now-base)[~mask];ss.append(int(vals.sum()))
            b,y,e,comp=[int(l.max()) for l in (base,now,full,np.where(mask,full,base))]
            c.update(hold=len(vals),S=ss[-1],Splus=int((vals>0).sum()),Sminus=int((vals<0).sum()),R=y*(1-b)*(1-e),
                L=(1-y)*max(b,e),bothfail=(1-b)*(1-e),bothwin=b*e,C=comp,comp0=comp-b,comp4=comp-e,net=y-comp,
                gain=y*(1-comp),harm=(1-y)*comp,d0=y-b,d4=y-e)
        c.update(n=len(ps),S_keep=c['S']/c['hold']);m[pre+a]=dict(c)
        if not pre:
            assert m[a]==old['mechanism'][a]
            spill.append(dict(arm=a,**m[a],**ci(np.array(ss),4-k)))
table('mechanism',spill)
for j,a in enumerate(A):
    x,y=W[:,j],V[:,j]
    flip[a]=dict(up=int((y>x).sum()),down=int((y<x).sum()),same=int((x==y).sum()),flip=int((x!=y).sum()),averaged_twice=int(twice[:,j].sum()),first=int(x.sum()),second=int(y.sum()))
table('flip_matrix',[dict(p=p,**{a:int(V[i,j]-W[i,j]) for j,a in enumerate(A)}) for i,p in enumerate(reps)])
table('stability',[dict(arm=a,**f,rate_primary=float(Y[:,i].mean()),rate_family=f['averaged_twice']/300) for i,(a,f) in enumerate(flip.items())])
sens={str(j):boot(twice[:,2]-twice[:,j],2) for j in (0,4)}
bound=dict(mechanism=m,main=dict(zip(A,map(int,Y.sum(axis=0)))),flip=flip,distribution=np.bincount(Y.sum(axis=1),minlength=11).tolist(),
    exact=exact,primary=primary,gamma=G,gamma_avg=GA,primary_avg=sens)
proof=read(R/'OutcomesPartial.json')
print('15-repeat reconstruction matches both pinned digests',sig(bound)==proof['first_sha']==proof['second_sha'])
assert sig(bound)==proof['first_sha']==proof['second_sha']
dump(T/'paired_400.json',bound)
counts=Counter();resources=[];eff=[];caps=[]
rows1=rows(H/'arms.csv');main={(r['p'],r['arm']):r for r in rows1 if r['phase']=='main'}
assert len(main)==1500
table('primary_arms',list(main.values()))
fields=['total_tokens','completion_tokens','reasoning_tokens','cached','uncached','prompt_tokens','nonreasoning_output','output_plus_reason_literal','cl100k_input','cl100k_output']
usage=defaultdict(Counter);seen=set();cost=D('0')
with P('analysis/calls.csv').open() as f:
    for t in csv.DictReader(f):
        if t['phase']!='main' or t['valid']!='1':continue
        p,a=t['p'],t['arm'];r,i=int(t['r']),int(t['seat'])
        assert (p,a) in main and (p,a,r,i) not in seen and 3<=r<=5 and 1<=i<=4
        seen.add((p,a,r,i));u=usage[p,a,r]
        for f in fields:u[f]+=int(t[f])
        u['cash_units']+=int(D(t['cash_cny'])*10**10);u['calls']+=1
assert len(seen)==18000 and len(usage)==4500 and all(t['calls']==4 for t in usage.values())
assert int(statistics.median(int(main[p,'on0']['total_tokens']) for p in ids)*2)==old['median_times_2']
for j,a in enumerate(A):
    for mode in ('full','deploy'):
        out=Counter()
        for p in ids:
            stop=(first[p,a] or 3) if mode=='deploy' else 3
            t=Counter()
            for i in range(stop):t.update(usage[p,a,i+3])
            pref='' if mode=='full' else 'deploy_'
            assert all(t[k]==int(main[p,a][pref+k]) for k in fields+['calls'])
            assert t['cash_units']==D(main[p,a][pref+'cash_cny'])*10**10
            out.update(t)
        c=old['curves']['main/'+a+'/'+mode]
        assert all(out[k]==c[k] for k in fields+['calls','cash_units']) and c['solved']==int(Y[:,j].sum()) and c['cash_units']==c['accrued_units']
        eff.append(dict(arm=a,mode=mode,solved=c['solved'],rate=c['rate'],**{k:c[k] for k in fields+['calls']},cash_cny=format(D(c['cash_units'])/10**10,'.10f'),
             **{k:c[k] for k in ['per_million_total','per_million_output','per_million_literal','per_cash_yuan']}))
    for pct in [50,75,100,125]:
        cap=old['median_times_2']*pct//200;u=Counter(solved=0,n=n,cap=cap,spent=0,started=0,rounds=0,complete=0)
        for p in ids:
            money=np.cumsum([usage[p,a,r]['total_tokens'] for r in range(3,6)])
            w=int((money<=cap).sum())
            u.update(solved=int(0<first[p,a]<=w),spent=int(money[w-1]) if w else 0,rounds=w,started=int(w>0),complete=int(w==3))
        assert dict(u)==old['cuts'][a+'/'+str(pct)]
        caps.append(dict(arm=a,percent=pct,rate=u['solved']/150,**dict(u)))
table('efficiency',eff);table('equal_tokens',caps)
strat=[];knowledge=[];mech={}
for a in A:
    s=old['strategy']['main/'+a];strat.append(dict(arm=a,**s))
    data={t:K[a+'/'+t] for t in ('outside','never_public','strict','edges')}
    assert data['outside']==data['never_public']
    knowledge.append(dict(arm=a,**{l+'_'+k:v for l in data for k,v in data[l].items()}))
    mech[a]=data
table('knowledge',knowledge);table('strategy',strat)
cv=read(U/'validation.json');prior=read(U/'prior.json');budget=prior['budget']
assert not prior['observed_heldout'] and prior['authorization']=='PENDING' and prior['learner']==sha((U/'policy.json').read_bytes())
decision=rows(U/'decisions.csv');folddata=[]
for pol in prior['choices']:
    v=cv['policy'][pol];sel=[r for r in decision if r['policy']==pol]
    assert len(sel)==150 and {r['p'] for r in sel}==set(ids)
    assert sum(int(t['matched']) for t in sel)==v['matched']
    assert abs(math.fsum(float(t['aug']) for t in sel)/150-v['dr'])<1e-12
    for i in range(1,6):
        group=[r for r in sel if int(r['fold'])==i]
        assert set(r['p'] for r in group)==set(cv['folds'][i-1]['validation'])
        folddata.append(dict(policy=pol,fold=i,n=len(group),matched=sum(int(t['matched']) for t in group),wins_on_matches=sum(int(t['observed_win'] or 0) for t in group),
            dr=statistics.mean(float(t['aug']) for t in group),ips=statistics.mean(float(t['ipw']) for t in group)))
table('cv_folds',folddata)
def unit(phase):
    vec=sorted(float(r['accrued_cny']) for r in rows1 if r['phase']==phase)
    return [statistics.mean(vec),vec[math.ceil(.9*len(vec))-1]]
pfx,sfx=unit('prefix'),unit('main')
assert abs(80*pfx[0]+480*sfx[0]-budget['mean'])<1e-8
norm=80*pfx[0]+480*sfx[0]*207/320
summary=dict(scope=scope,arms=A,n=150,rep=reps,exclusions=sorted(set(plan['repeated'])-set(reps)),binding=sig(bound),
    same_k=com,commmean=commmean,paired=paired,mechanism=spill,outcomes=bound,strategy=strat,knowledge=mech,
    efficiency=eff,caps=caps,domain=old['domain'],flips_by_problem=np.abs(V-W).sum(axis=1).tolist(),folds=folddata,
    prefix_unit=pfx,arm_unit=sfx,estimated=norm,budget=budget,validated_main_seats=len(seen))
dump(B/'results.json',summary)
print('Communication pp',commmean,'flips',np.abs(V-W).sum(),'budgets',pfx,sfx,norm)
for j,a in enumerate(A):print(a,bound['main'][a],flip[a],[(v['accessible'],v['used']) for v in (mech[a]['outside'],mech[a]['strict'])])
