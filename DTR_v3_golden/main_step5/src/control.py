"""Offline Stage 3 decision map and honest block-cross-fit on primary stage 2 only. No API."""
from common import *
import numpy as np
from scipy.special import expit
from scipy.optimize import minimize
from stats_a import route
CTL=ROOT/'control'
ACTION=[a for k in range(5) for a in combinations(S,k)]
HALF=[a for a in ACTION if len(a)==2]
FEAT=['no_proof','cut','error_twice','shared_route','private','no_route','same_action']
NAMES=['bias']+['mean_'+s for s in FEAT]+['contrast_'+s for s in FEAT]+['dose'+str(k) for k in range(1,5)]+['int_'+s for s in FEAT]
POLICIES=('Keep','Reset4','Random2','Whom','When','Control')
def features(events):
    by={(e['round'],e['seat']):e for e in events}
    require(len(events)==8 and set(by)=={(r,i) for i in S for r in (1,2)},'expected prefix observations only')
    last=Counter(route(by[2,i]['tactics']) for i in S);out=[]
    for i in S:
        x,y=[by[r,i] for r in [1,2]]
        path=route(y['tactics'])
        out.append([sum(not e['attempted'] for e in (x,y))/2,
            sum(e['finish']=='length' for e in (x,y))/2,
            int(bool(x['error']) and x['error']==y['error']),int(bool(path) and last[path]>1),
            int(any((e['lemma'] or {}).get('ok') and not e['shared'] for e in (x,y))),
            int(not path),int(x['has_action'] and x['action']==y['action'])])
    return np.array(out,dtype=np.float64)
def transform(x,a):
    mu=x.mean(axis=0);contrast=(x[np.asarray(a,dtype=int)-1]-mu).sum(axis=0)/2
    return np.concatenate(([1],mu,contrast,[len(a)==k for k in range(1,5)],mu*len(a)/4))
def train(X,y):
    require(X.shape==(len(y),len(NAMES)) and len(set(y))==2,'training matrix')
    def obj(b):
        h=X@b
        v=(np.logaddexp(0,h)-y*h).sum()+4*np.dot(b[1:],b[1:])
        grad=X.T@(expit(h)-y);grad[1:]+=8*b[1:]
        return v,grad
    opt=minimize(obj,np.zeros(X.shape[1]),jac=True,method='BFGS',options=dict(gtol=1e-8,maxiter=1000))
    require(float(np.abs(opt.jac).max())<1e-5,'nonconvergence')
    return opt.x
def probabilities(x,b):
    return {a:float(expit(transform(x,a)@b)) for a in ACTION}
def decide(scores,draw):
    require(tuple(sorted(draw)) in HALF and set(scores)==set(ACTION),'decision support')
    half=max(HALF,key=lambda a:scores[a])
    when=tuple(draw) if sum(scores[a] for a in HALF)/6-scores[()]>=.03 else ()
    utility=lambda a:scores[a]-.005*len(a)
    best=max(ACTION,key=utility)
    joint=best if utility(best)-utility(())>=.03 else ()
    return dict(Keep=(),Reset4=tuple(S),Random2=tuple(draw),Whom=half,When=when,Control=joint)
def fold_id(n):
    keys=sorted(range((n+11)//12),key=lambda i:sha(['DTR3-control-5fold-fixed',i]))
    return [keys.index(i//12)%5 for i in range(n)]
def summary(rows):
    def total(k):return math.fsum(t[k] for t in rows)
    n=len(rows);match=total('matched');wt=total('w')
    return dict(n=n,matched=int(match),solved_on_matches=int(total('observed_win')),match_rate=ratio(total('observed_win'),match),
                ips=total('ipw')/n,dr=total('aug')/n,ess=wt*wt/sum(t['w']**2 for t in rows) if wt else 0,
                predicted=total('score')/n,mean_k=total('k')/n,triggered=int(sum(t['k']>0 for t in rows)),
                brier_matched=ratio(sum((t['score']-t['observed_win'])**2 for t in rows if t['matched']),match),
                k_counts=[sum(t['k']==k for t in rows) for k in range(5)])
def fit(interim=False):
    if interim:
        require(CTL==ROOT/'checkpoint_22214/control' and ANA==CTL.parent/'analysis' and read(ROOT/'DISPATCH_STOPPED')['temporary'],'offline checkpoint path')
        z=read(ANA/'DualStatistics.json')
        require(z['status']=='INTERIM' and z['primary']==150 and z['differences']==0 and (CTL.parent/'audit/certified.jsonl').is_file(),'unreconciled primary')
    else:require((ROOT/'MAIN_STEP5_CLOSED').is_file(),'offline after closure only')
    require(fhash(CTL/'DECISIONS.md')==(CTL/'DECISIONS.sha256').read_text().split()[0],'policy precommit')
    main=read(ANA/'DualStatistics.json')['main'];s=selection();ps=s['selected']
    require(len(ps)==main['n']>=60,'too few families for five grouped folds')
    m={x['p']:x for x in csvrows(ANA/'matrix.csv') if x['group']=='first'};assign=fold_id(len(ps))
    actions={};feat={};by={};inputs=[];observed={}
    for j,p in enumerate(ps):
        ev=block(p,'prefix')['events']
        require(not any(t['verified'] for t in ev) and s['allocation'][p]['slot']==j+1,'wrong history')
        x=feat[p]=features(ev)
        for i,vector in enumerate(x,1):inputs.append(dict(p=p,fold=assign[j]+1,seat=i,**dict(zip(FEAT,vector.tolist()))))
        perm=s['allocation'][p]['mask_order']
        actions[p]=[tuple(sorted(perm[:k])) for k in range(5)]
        obs={}
        for k,a in enumerate(actions[p]):
            y=int(block(p,'on'+str(k))['solved']);obs[a]=y
            require(y==int(m[p]['on'+str(k)]),'independent outcome check')
        observed[p]=obs
        by[p]=(np.stack([transform(x,a) for a in obs]),np.array(list(obs.values()),dtype=float))
    def learn(train_ids):
        X,Y=zip(*[by[p] for p in train_ids])
        return train(np.concatenate(X),np.concatenate(Y))
    records=[];folds=[];pred=[];cal=[];oof={}
    text=lambda a:''.join(map(str,a)) or '-'
    for f in range(5):
        train_ids=[p for i,p in enumerate(ps) if assign[i]!=f];test_ids=[p for p in ps if p not in train_ids]
        b=learn(train_ids)
        folds.append(dict(fold=f+1,train_n=len(train_ids),validation=test_ids,weights=b.tolist()))
        for p in test_ids:
            s1=probabilities(feat[p],b)
            require(p not in oof,'reused validation subject')
            oof[p]=s1
            selected=decide(s1,actions[p][2]);obs=observed[p]
            for a in ACTION:
                pred.append(dict(p=p,fold=f+1,action=text(a),prediction=s1[a],observed=obs.get(a,'')))
                if a in obs:cal.append((obs[a],s1[a]))
            for policy,a in selected.items():
                k=len(a);matched=int(a in obs)
                w=matched*(math.comb(4,k) if policy in ('Whom','Control') else 1)
                y=obs.get(a,0)
                records.append(dict(p=p,fold=f+1,policy=policy,k=k,choice=text(a),observed_mask=text(actions[p][k]),
                   matched=matched,observed_win=y if matched else None,score=s1[a],w=w,ipw=w*y,aug=s1[a]+w*(y-s1[a])))
    require(len(oof)==len(ps) and len(cal)==5*len(ps),'cross-fit bookkeeping')
    table(CTL/'features.csv',inputs);table(CTL/'predictions.csv',pred);table(CTL/'decisions.csv',records)
    stats={pol:summary([dict(t,observed_win=t['observed_win'] or 0) for t in records if t['policy']==pol]) for pol in POLICIES}
    for k,pol in [(0,'Keep'),(4,'Reset4'),(2,'Random2')]:
        require(stats[pol]['solved_on_matches']==main['curves'][f'main/on{k}/full']['solved'],'anchor')
    for pol in ('Keep','Reset4','Random2','When'):
        require(abs(stats[pol]['match_rate']-stats[pol]['dr'])<1e-12 and stats[pol]['matched']==len(ps),'matched policy')
    full=learn(ps)
    model=dict(version=1,fit='penalized binomial logit',stage='main_first_blocks_only',features=FEAT,feature_order=NAMES,
               weights=full.tolist(),n=len(ps),advanced_cut=.03,penalty_per_seat=.005,action_order=[text(a) for a in ACTION],
               script=fhash(Path(__file__)),source=sha(ps),contract=fhash(CTL/'DECISIONS.md'),authorization=False)
    put(CTL/'policy.json',model,locked=True)
    put(CTL/'validation.json',dict(folds=folds,policy=stats,model=fhash(CTL/'policy.json'),observations=len(cal),
             validation_brier=sum((y-z)**2 for y,z in cal)/len(cal),training_repeats=0,heldout_access=0))
    signal('offline CV',len(ps),len(cal),len(folds))
if __name__=='__main__':fit()
