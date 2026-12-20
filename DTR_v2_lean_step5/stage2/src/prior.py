"""Post-closure, local-only exploration of the single pre-registered prefix decision.
No model adapter or credentials are imported. The execution guard precedes data access.
"""
import numpy as np, math, csv
from collections import Counter
from itertools import combinations
from common import ROOT, read, fhash, put, sha
from rawcodec import raw, decode
from tables import write_csv
A=ROOT/'analysis';D=ROOT/'data';L=ROOT/'logs';O=A/'prior'
SEED=20261214
N=20000
XKEYS=('role','recurrence','truncated','facts','log_code','stall','peer_errors')
def guard():
    if not __debug__: raise RuntimeError('assertions required')
    for flag in [ROOT/'STAGE2_CLOSED',ROOT.parent/'STAGE2_CLOSED']:
        if not flag.is_file(): raise RuntimeError('analysis unavailable before Stage 2 closure')
    closed=read(ROOT/'STAGE2_CLOSED')
    assert read(ROOT.parent/'STAGE2_CLOSED')==closed and closed['closed']
    assert all(fhash(ROOT/name)==v for name,v in closed['pins'].items())
    stats=read(A/'DualStatistics.json')
    assert stats['ok'] and stats['disagreements']==0
    assert all(fhash(A/name)==v for name,v in stats['sha256'].items())
    assert read(A/'ClosedEntryTests.json')['credentials_accessed']==0
    return closed
def boot(n):
    return np.random.Generator(np.random.PCG64(SEED)).integers(0,n,(N,n)) if n else None
def band(u,idx,den=None):
    u=np.asarray(u,dtype=float)
    d=np.ones(u.shape) if den is None else np.asarray(den,dtype=float)
    if not len(u) or d.sum()==0:
        return dict(n=len(u),mean=None,lo=None,hi=None,valid=0,degenerate=True)
    num=u[idx].sum(1);bot=d[idx].sum(1)
    ok=bot>0; rr=num[ok]/bot[ok];lo,hi=np.quantile(rr,[.025,.975])
    return dict(n=len(u),mean=float(u.sum()/d.sum()),lo=float(lo),hi=float(hi),valid=len(rr),degenerate=bool(rr.min()==rr.max()))
def paired(x,y):
    u=np.array(x);v=np.array(y);d=u-v
    return dict(**band(d,boot(len(d))),x=int(u.sum()),y=int(v.sum()),wins=int((d>0).sum()),losses=int((d<0).sum()))
def code_len(q,r,i):
    t=decode(raw(q,'prefix',r,i)['content'])
    return len(t['proof'])+len(t['justify'])
def features(s,pr,rs,ss):
    q=s['id'];ev=pr['events'];assert not pr['solved'] and len(ev)==12
    state=set();errs=set();stuck=False;new=[0,0,0]
    for r in (1,2,3):
        block=[e for e in ev if e['round']==r]
        ecur={e['error']for e in block if e['error']}
        stuck=stuck or bool(ecur & errs);errs |= ecur
        fresh={''.join(e['lemma_goal'].split()) for e in block if (e['lemma']or{}).get('ok')}
        new[r-1]=len(fresh-state);state |=fresh
    card=[];scores=[]
    for j in range(1,5):
        z=ss[q,'prefix',j]
        assert z['role']==s['roles'][j-1]
        nchar=sum(code_len(q,r,j) for r in range(1,4))
        stall=int(z['stale'] or z['same_action'])
        score=6*z['recurrence']+3*(z['facts']==0)+z['peer_errors']+z['truncated']+3*stall
        scores.append(score)
        card.append(dict(q=q,slot=s['slot'],domain=s['domain'],seat=j,role=z['role'],
            recurrence=z['recurrence'],truncated=z['truncated'],facts=z['facts'],code_chars=nchar,
            log_code=math.log1p(nchar),stale_error=z['stale'],same_action=z['same_action'],stall=stall,
            peer_errors=z['peer_errors'],score_times3=score,
            **{g+'_gain':ss[q,g+'4',j]['y']-ss[q,g+'0',j]['y'] for g in ('on','off')}))
    routes=[ss[q,'prefix',i]['last_route']for i in range(1,5)if ss[q,'prefix',i]['last_route']not in ('','other')]
    collapse=len(routes)>=3 and len(set(routes))==1
    progress=sum(new[1:])>0
    trg=(not progress) and (collapse or stuck)
    best={p:scores[p[0]-1]+scores[p[1]-1] for p in combinations(range(1,5),2)}
    support=[p for p,v in best.items()if v==max(best.values())]
    mask=tuple(sorted(s['mask_order'][:2]));wt=6/len(support) if mask in support else 0.0
    assert mask==tuple(sorted(rs[q,'on2']['mask']))==tuple(sorted(rs[q,'off2']['mask']))
    row=dict(q=q,domain=s['domain'],slot=s['slot'],new1=new[0],new2=new[1],new3=new[2],
             repeated_error=int(stuck),collapse=int(collapse),trigger=int(trg),
             state='progress'if progress else 'stall'if trg else 'no_trigger',
             scores_x3=scores,choices=list(support),mask=mask,weight=wt)
    return card,row
def matrix(seats,variables):
    xs=[]
    for k in variables:
        if k=='role':xs.extend([[int(r['role']==j)for r in seats]for j in range(1,5)])
        else:xs.append([r[k]for r in seats])
    return np.asarray(xs,float).T
def train(X,y,role):
    mu=X.mean(0);sd=X.std(axis=0)
    sd[sd==0]=1
    if role:sd[:4]=1
    V=(X-mu)/sd
    slope=np.linalg.solve(V.T@V+10*np.eye(V.shape[1]),V.T@(y-y.mean()))
    return mu,sd,float(y.mean()),slope
def fit(seats,rs,order,reps,g,key):
    keys=[key]if key!='joint'else list(XKEYS)
    names=['role'+str(i)for i in range(1,5)]+keys[1:]if 'role'in keys else keys
    X=matrix(seats,keys);y=np.array([r[g+'_gain'] for r in seats],dtype=float)
    assert X.shape==(4*len(order),len(names)) and len(seats)==len(y)
    out=[];unseen=[]
    for p,q in enumerate(order):
        a=np.arange(len(y))//4==p
        assert {v['q']for v,b in zip(seats,a)if b}=={q}
        mu,sd,avg,w=train(X[~a],y[~a],'role'in keys)
        pred=avg+((X[a]-mu)/sd)@w
        for j,z in enumerate(pred):
            out.append(dict(q=q,seat=j+1,comm=g,model=key,baseline=avg,pred=float(z),obs=float(y[a][j])))
        if q in reps:
            t=np.array(rs[q,'r'+g+'4']['z'])-np.array(rs[q,'r'+g+'0']['z'])
            unseen.append(((t-avg)**2-(t-pred)**2).mean())
    m0=np.array([(t['obs']-t['baseline'])**2 for t in out]).reshape(-1,4).mean(1)
    m=np.array([(t['obs']-t['pred'])**2 for t in out]).reshape(-1,4).mean(1)
    full=train(X,y,'role'in keys)[-1]
    return dict(comm=g,model=key,baseline_mse=float(m0.mean()),model_mse=float(m.mean()),
         mse_reduction=band(m0-m,boot(len(order))),rep_reduction=band(unseen,boot(len(unseen))),
         descriptive_slopes=dict(zip(names,map(float,full)))),out
def weighted(rows,p):
    w=np.array([(1-p)+p*r['weight']for r in rows]);y=np.array([r['half']for r in rows])
    assert w.min()>=0 and w.max()<=6
    n=len(rows);I=boot(n)
    wt=w.sum()
    if wt:
        delta=float(w@y/wt-y.mean())
        den=w[I].sum(1);ok=den>0
        yr=y[I][ok];samples=(w[I][ok]*yr).sum(1)/den[ok]-yr.mean(1)
        lo,hi=map(float,np.quantile(samples,[.025,.975]));valid=len(samples)
        ess=float(wt**2/(w@w))
    else:delta=lo=hi=None;valid=0;ess=0.
    return dict(intensity=p,n=n,matched=int((w>0).sum()),ess=ess,weight_total=float(wt),uniform=float(y.mean()),
          weighted=band(w*y,I),contrast=band((w-1)*y,I),normalized=band(w*y,I,w),
          normalized_contrast=dict(mean=delta,lo=lo,hi=hi,valid=valid))
def policies(rows,rs,tag):
    pref='r' if tag=='redraw'else ''
    out=[]
    for f in rows:
        q=f['q']
        if tag!='main'and (q,'ron2')not in rs:continue
        assert list(f['mask'])==sorted(rs[q,pref+'on2']['mask'])
        a,b,c=[rs[q,pref+'on'+str(i)]['solved']for i in [0,2,4]]
        out.append(dict(**f,draw=tag,keep=a,half=b,clear=c,adaptive=b if f['trigger']else a))
    strata={}
    for name in ('all','stall','no_trigger','progress','no_progress','carry'):
        sub=[v for v in out if name=='all' or v['state']==name or (name=='no_progress'and v['state']!='progress')
             or (name=='carry'and not v['trigger'])]
        def compare(k,h):return paired([r[k]for r in sub],[r[h]for r in sub])
        strata[name]=dict(half_vs_keep=compare('half','keep'),half_vs_clear=compare('half','clear'),
                        adaptive_vs_half=compare('adaptive','half'),adaptive_vs_keep=compare('adaptive','keep'))
    return dict(draw=tag,whom={k:weighted(out,p)for k,p in [('target',1.),('blend',.5)]},when=strata),out
def main():
    c=guard()
    score=read(A/'event_score.json');sel=read(D/'selected.json')
    rs={(v['q'],v['arm']):v for v in score['runs']};ss={(v['q'],v['arm'],v['seat']):v for v in score['seats']}
    order=[s['id']for s in sel];reps=[q for q in order if (q,'ron2')in rs]
    assert len(order)==c['main']and len(reps)==c['redraws']
    F=[];Q=[];pred=[];est=[];actions=[];result={};sub={}
    for s in sel:
        prefix=read(L/'runs'/s['id']/'prefix.json')
        a,b=features(s,prefix,rs,ss);F+=a;Q.append(b)
    for g in ('off','on'):
        for key in (*XKEYS,'joint'):
            summary,o=fit(F,rs,order,reps,g,key)
            pred+=o;est.append(summary)
        sub[g]={}
        for field in ('role','seat'):
            for k in range(1,5):
                t=[v for v in F if v[field]==k]
                assert len(t)==len(order)
                sub[g][field+str(k)]=paired([ss[v['q'],g+'4',v['seat']]['y']for v in t],[ss[v['q'],g+'0',v['seat']]['y']for v in t])
        sub[g]['all']=band([np.mean([r[g+'_gain']for r in F if r['q']==q]) for q in order],boot(len(order)))
    for tag in ['main','rep_original','redraw']:
        summary,rows=policies(Q,rs,tag)
        result[tag]=summary;actions.extend(rows)
    assert len(actions)==len(sel)+2*len(reps)
    assert [t['q']for t in actions if t['draw']=='rep_original']==[t['q']for t in actions if t['draw']=='redraw']==reps
    for fn,r in [('features',F),('decisions',actions),('predictions',pred),('models',est)]:write_csv(O/(fn+'.csv'),r)
    put(O/'prior.json',dict(stage2_closed=fhash(ROOT/'STAGE2_CLOSED'),plan=fhash(ROOT/'docs/PRIOR_ANALYSIS_PLAN.md'),
        events=fhash(A/'event_score.json'),n=len(order),b=len(reps),boot=N,seed=SEED,models=est,gains=sub,policy=result,
        groups=dict(Counter(v['state']for v in Q)),sources=[fhash(Path)for Path in [ROOT/'src/prior.py',ROOT/'src/rawcodec.py']]))
    print('Post-closure prior',len(F),'seats',len(pred),'holdout predictions',len(actions),'family records')
if __name__=='__main__':main()
