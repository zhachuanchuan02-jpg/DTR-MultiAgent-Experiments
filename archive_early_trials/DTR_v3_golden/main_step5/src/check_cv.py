"""Independent checks of training, propensity calculations, and blank randomization slots.
Reads only Stage 2, no inference or held-out content. Derives covariates directly from
receipts, outcomes from the certified proof index, and checks all 26 score equations.
"""
from common import *
from stats_b import family,tactics,errhash
from replay import parse
CTL=ROOT/'control'
def check(interim=False):
    if interim:require(CTL==ROOT/'checkpoint_22214/control' and AUDIT==CTL.parent/'audit' and read(ROOT/'DISPATCH_STOPPED')['temporary'],'checkpoint review')
    else:require(read(ROOT/'MAIN_STEP5_CLOSED')['status']=='MAIN_STEP5_CLOSED','gate')
    schedule=read(CTL/'prior.json');reg=read(CTL/'policy.json');cv=read(CTL/'validation.json');sel=selection()
    require(schedule['authorization']=='PENDING' and schedule['observed_heldout']==0 and reg['authorization']==False,'policy state')
    pauses=schedule['positions']
    pairs=set(combinations(S,2));policy=set(schedule['choices'])
    require(len(pauses)==80 and len(policy)==6 and schedule['declared_max']==80*(8+12*6),'budget')
    for j,t in enumerate(pauses):
        require(t['position']==j+1 and len(t['order'])==6 and set(t['order'])==policy and tuple(t['draw']) in pairs,'invalid blank position')
    for j in range(0,80,6):
        g=pauses[j:j+6]
        require(len({tuple(t['draw']) for t in g})==len(g) and all(len({t['order'][k] for t in g})==len(g) for k in range(6)),'unbalanced order')
    assigned=sel['selected'];n=len(assigned);d=dbopen()
    lab={tuple(r['tag'].split('.')) for r in rows(AUDIT/'certified.jsonl')}
    cols={(s['p'],int(s['seat'])):s for s in csvrows(CTL/'features.csv')}
    details={(s['p'],s['policy']):s for s in csvrows(CTL/'decisions.csv')}
    tests={p:ff['fold'] for ff in cv['folds'] for p in ff['validation']}
    require(len(cols)==4*n and len(details)==6*n and set(tests)==set(assigned) and len(cv['folds'])==5,'validation keys')
    for j in range(0,n,12):require(len({tests[p] for p in assigned[j:j+12]})==1,'block split across folds')
    obs={};features={}
    for p in assigned:
        bb=block(p,'prefix')
        body={(e['round'],e['seat']):e for e in bb['events']}
        x={}
        for row in d.execute("select r,i,answer from seats where p=? and arm='prefix' and status='ok'",(p,)):
            r=row['r'];i=row['i'];e=body[r,i]
            ans=json.loads(row['answer']);b=parse(ans['content']);err=errhash(e['full'].get('error'),b['proof'])
            lab_key=(p,'prefix',f'{r}{i}')
            require((*lab_key,'full') not in lab and (r,i) not in x,'prefix eligibility')
            private=(*lab_key,'lemma') in lab and not e['shared']
            x[r,i]=(int(not bool(b['proof'])),int(ans['finish']=='length'),err,family(tactics(b['proof'])),int(private),
                    tuple(' '.join(b[k].split()) for k in ['fact','justify','proof']))
        require(len(x)==8,'prefix quota')
        features[p]=[]
        for i in S:
            u,v=x[1,i],x[2,i]
            other=[x[2,j][3] for j in S if j!=i]
            vi=[(u[0]+v[0])/2,(u[1]+v[1])/2,int(bool(u[2]) and u[2]==v[2]),int(v[3]!=0 and v[3] in other),
                 max(u[4],v[4]),int(v[3]==0),int(any(u[5]) and u[5]==v[5])]
            require(vi==[float(cols[p,i][a]) for a in reg['features']] and tests[p]==int(cols[p,i]['fold']),'feature mismatch')
            features[p].append(vi)
        obs[p]={}
        for k in range(5):
            choice=tuple(sorted(sel['allocation'][p]['mask_order'][:k]))
            obs[p][choice]=int(any((p,'on'+str(k),str(r)+str(i),'full') in lab for r in (3,4,5) for i in S))
    d.close()
    def vector(p,a):
        x=features[p];mean=[sum(col)*.25 for col in zip(*x)]
        centered=[(sum(x[i-1][j] for i in a)-len(a)*mean[j])*.5 for j in range(7)]
        return [1,*mean,*centered,*[int(len(a)==k) for k in range(1,5)],*[s*len(a)/4 for s in mean]]
    def prediction(z,b):
        return 1/(1+math.exp(-math.fsum(q*t for q,t in zip(z,b))))
    grads=[];cal=[];metrics=defaultdict(list)
    for ff in cv['folds']+[dict(fold=0,validation=[],train_n=n,weights=reg['weights'])]:
        loss=ff['weights'];g=[0.]+[8*v for v in loss[1:]]
        train=[p for p in assigned if p not in ff['validation']]
        require(len(train)==ff['train_n'] and len(g)==26 and not (set(train)&set(ff['validation'])),'training overlap')
        for p in train:
            for a,out in obs[p].items():
                z=vector(p,a);delta=prediction(z,loss)-out
                for l,q in enumerate(z):g[l]+=q*delta
        grads.append(max(map(abs,g)))
        for p in ff['validation']:
            for a,out in obs[p].items():cal.append((prediction(vector(p,a),loss)-out)**2)
            for tag in policy:
                row=details[p,tag];a=tuple(map(int,row['choice'].replace('-','')))
                pred=prediction(vector(p,a),loss)
                match=int(a in obs[p]);y=obs[p].get(a,0)
                weight=match*([1,4,6,4,1][len(a)] if tag in ('Control','Whom') else 1)
                require(match==int(row['matched']) and int(row['w'])==weight and (row['observed_win']==str(y) if match else row['observed_win']=='') and abs(pred-float(row['score']))<1e-12,'match or outcome discrepancy')
                metrics[tag].append((weight,y,pred))
    require(max(grads)<1e-5 and len(cal)==n*5 and abs(math.fsum(cal)/len(cal)-cv['validation_brier'])<1e-12,'fit or calibration drift')
    for label,triples in metrics.items():
        m=cv['policy'][label]
        require(len(triples)==n and sum(t[0]>0 for t in triples)==m['matched'] and sum(t[1] for t in triples)==m['solved_on_matches'],'validation counts')
        w=[u for u,y,z in triples]
        eff=sum(w)**2/sum(u*u for u in w) if sum(w) else 0
        agg=math.fsum(u*y+(1-u)*z for u,y,z in triples)/n
        ips=sum(u*y for u,y,z in triples)/n
        require(max(abs(eff-m['ess']),abs(agg-m['dr']),abs(ips-m['ips']))<1e-12,'validation estimate discrepancy')
    return dict(positions=len(pauses),heldout_reads=0,heldout_calls=0,raw_prefix_receipts=n*8,
       covariate_cells=28*n,policy_decisions=6*n,calibration_rows=len(cal),training_equations=len(grads)*26,
       max_score_residual=max(grads),score_residuals=grads,balanced_positions=True,estimator_disagreements=0)
if __name__=='__main__':print(check())
