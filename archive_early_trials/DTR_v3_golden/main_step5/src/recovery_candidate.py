"""Reproduce only the byte-identical, pending pre-incident candidate from pinned main data.
The original decision function is used. No dispatch, closure, or held-out data.
"""
from recovery_barriers import *
from control import (ACTION, HALF, FEAT, NAMES, POLICIES, features, fold_id, train, transform,
                     probabilities, decide, summary, np)
OLD=ROOT/'work/pause_22312'
DST=OUT/'candidate_rebuilt'
def restore():
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'checkpoint only')
    require(fhash(ROOT/'SHA256SUMS')==read(OUT/'IndexCoverage.json')['original_index'],'index changed')
    index={row.split('  ',1)[1]:row[:64] for row in (ROOT/'SHA256SUMS').read_text().splitlines()}
    for f in ('src/control.py','control/DECISIONS.md','data/selection.json','analysis/DualStatistics.json'):
        require(fhash(ROOT/f)==index[f],'unrecognized input')
    for f in ('matrix.csv','arms.csv'):
        require(fhash(OLD/f)==index['checkpoint_22214/analysis/'+f],'missing anchored export')
    DST.mkdir(exist_ok=True)
    prior=read(ANA/'DualStatistics.json')
    require(prior['status']=='INTERIM' and prior['primary']==150 and prior['differences']==0,'wrong primary')
    sel=selection();ps=sel['selected'];fold=fold_id(len(ps))
    truth={r['p']:r for r in csvrows(OLD/'matrix.csv') if r['group']=='first'}
    require(len(ps)==150 and set(ps)==set(truth),'matrix subjects')
    def code(a):return ''.join(map(str,a)) or '-'
    inputs=[];data={};answers={};mask={};X=[];Y=[]
    for j,p in enumerate(ps):
        q=block(p,'prefix')['events']
        require(not any(e['verified'] for e in q) and sel['allocation'][p]['slot']==j+1,'prefix eligibility')
        data[p]=features(q)
        for i,x in enumerate(data[p],1):
            inputs.append(dict(p=p,fold=fold[j]+1,seat=i,**dict(zip(FEAT,x.tolist()))))
        order=sel['allocation'][p]['mask_order']
        mask[p]=[tuple(sorted(order[:k])) for k in range(5)]
        answers[p]={a:int(block(p,'on'+str(k))['solved']) for k,a in enumerate(mask[p])}
        for k,a in enumerate(mask[p]):
            require(answers[p][a]==int(truth[p]['on'+str(k)]),'prefix matrix drift')
            X.append(transform(data[p],a));Y.append(answers[p][a])
    X=np.stack(X);Y=np.asarray(Y,dtype=float)
    fits=[];pred=[];decisions=[];errors=[]
    for f in range(5):
        keep=np.repeat(np.array(fold)!=f,5)
        w=train(X[keep],Y[keep])
        test=[p for j,p in enumerate(ps) if fold[j]==f]
        fits.append(dict(fold=f+1,train_n=int(keep.sum()//5),validation=test,weights=w.tolist()))
        for p in test:
            scores=probabilities(data[p],w)
            for a in ACTION:
                measured=answers[p].get(a,'')
                pred.append(dict(p=p,fold=f+1,action=code(a),prediction=scores[a],observed=measured))
                if measured!='':errors.append((measured-scores[a])**2)
            for name,a in decide(scores,mask[p][2]).items():
                match=int(a in answers[p]);k=len(a);v=answers[p].get(a,0)
                weight=match*(math.comb(4,k) if name in ('Whom','Control') else 1)
                decisions.append(dict(p=p,fold=f+1,policy=name,k=k,choice=code(a),observed_mask=code(mask[p][k]),
                    matched=match,observed_win=v if match else None,score=scores[a],w=weight,ipw=weight*v,
                    aug=scores[a]+weight*(v-scores[a])))
    require(len(errors)==750 and len(pred)==2400 and len(decisions)==900 and len(inputs)==600,'fold sizes')
    for name,rs in [('features.csv',inputs),('decisions.csv',decisions),('predictions.csv',pred)]:
        table(DST/name,rs)
    perf={name:summary([dict(r,observed_win=r['observed_win'] or 0) for r in decisions if r['policy']==name]) for name in POLICIES}
    for k,policy in [(0,'Keep'),(2,'Random2'),(4,'Reset4')]:
        require(perf[policy]['solved_on_matches']==prior['main']['curves'][f'main/on{k}/full']['solved'],'matched anchor')
    coef=train(X,Y)
    model=dict(version=1,fit='penalized binomial logit',stage='main_first_blocks_only',features=FEAT,feature_order=NAMES,
               weights=coef.tolist(),n=len(ps),advanced_cut=.03,penalty_per_seat=.005,action_order=[code(a) for a in ACTION],
               script=fhash(ROOT/'src/control.py'),source=sha(ps),contract=fhash(ROOT/'control/DECISIONS.md'),authorization=False)
    put(DST/'policy.json',model)
    put(DST/'validation.json',dict(folds=fits,policy=perf,model=fhash(DST/'policy.json'),observations=len(errors),
                    validation_brier=sum(errors)/len(errors),training_repeats=0,heldout_access=0))
    # Blank positions only. No IDs or source from a new dataset.
    empty=[]
    for j in range(80):
        cycle,pos=divmod(j,6)
        masks=sorted(HALF,key=lambda x:sha(['DTR-S3-pair-v1',cycle,list(x)]))
        order=sorted(POLICIES,key=lambda x:sha(['DTR-S3-arms-v1',cycle,x]))
        empty.append(dict(position=j+1,draw=list(masks[pos]),order=order[pos:]+order[:pos]))
    price=csvrows(OLD/'arms.csv')
    def cost(ph):
        ys=[float(r['accrued_cny']) for r in price if r['phase']==ph]
        return sum(ys)/len(ys),sorted(ys)[math.ceil(.9*len(ys))-1]
    prelim,main=cost('prefix'),cost('main')
    cost1,cost2=[80*v+480*u for v,u in zip(prelim,main)]
    draft=dict(version=1,authorization='PENDING',observed_heldout=0,learner=fhash(DST/'policy.json'),method=model['contract'],
       positions=empty,unit='eligible question',condition='after two unsuccessful rounds',communication='on',prefix=8,arm_calls=12,
       choices=list(POLICIES),contrasts=[['Whom','Random2'],['When','Random2'],['Control','Random2']],alpha=.05,
       correction='Holm 3 one-sided exact matched McNemar tests',
       declared_max=6400,budget=dict(mean=cost1,p90_sum=cost2,v2=336,unit_hold=.105,warning=800,hard=900),counterfactual_reuse=False)
    put(DST/'prior.json',draft)
    digest={f.name:fhash(f) for f in DST.iterdir() if f.is_file()}
    same={f:h==index['checkpoint_22214/control/'+f] for f,h in digest.items()}
    print('Reproduced original hashes',same)
    require(len(digest)==6 and all(same.values()),'candidate reconstruction differs, cannot promote')
    put(OUT/'CandidateRecovery.json',dict(status='REPRODUCED_PENDING_ONLY',authorization=False,heldout_access=0,
        source='first 150 complete main blocks, no repeats',folds=5,observations=750,comparisons=len(digest),
        differences=0,sha256=digest,receipt_level_recheck=False,gate=False))
if __name__=='__main__':restore()
