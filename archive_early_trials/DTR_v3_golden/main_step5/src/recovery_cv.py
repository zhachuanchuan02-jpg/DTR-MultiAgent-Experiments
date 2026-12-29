"""Independent validation of the historical, non-authorizing cross-fit.
Predictors are checked against committed events. No raw receipt read is claimed.
"""
from recovery_statistics import *
from itertools import chain
def validate(fresh):
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'scope')
    pins=index();path=OUT/'candidate_rebuilt'
    for f in path.glob('*'):require(fhash(f)==pins['checkpoint_22214/control/'+f.name],'candidate drift')
    z=read(path/'prior.json');reg=read(path/'policy.json');cv=read(path/'validation.json')
    require(z['observed_heldout']==0 and z['authorization']=='PENDING' and reg['authorization']==False and len(z['positions'])==80,'guard')
    pairs=set(combinations(S,2));names=z['choices'];require(len(names)==len(set(names))==6,'choices')
    for start in range(0,80,6):
        span=z['positions'][start:start+6];size=len(span)
        sets={tuple(r['draw']) for r in span}
        require(sets<=pairs and len(sets)==size and all(sorted(t['order'])==sorted(names) for t in span),'ordinal schedule')
        require(all(len(set(col))==size for col in zip(*(t['order'] for t in span))),'order')
    sel=selection();ps=sel['selected'];n=len(ps)
    certified=wins(fresh);lemmas=({r['tag'] for r in rows(DR/'certified.jsonl') if r['tag'].endswith('.lemma')} if fresh else
        {r['case']['tag'] for r in rows(DR/'clean_jobs.jsonl') if r['case']['tag'].endswith('.lemma')})
    data={(r['p'],int(r['seat'])):r for r in csvrows(path/'features.csv')}
    decision={(r['p'],r['policy']):r for r in csvrows(path/'decisions.csv')}
    predicted={(r['p'],r['action']):r for r in csvrows(path/'predictions.csv')}
    folds={p:f['fold'] for f in cv['folds'] for p in f['validation']}
    require(len(folds)==n==sum(len(f['validation']) for f in cv['folds'])==150 and set(folds)==set(ps),'fold exactness')
    for j in range(0,n,12):require(len(set(folds[p] for p in ps[j:j+12]))==1,'cluster split')
    X={};Y={}
    for p in ps:
        first,second=[read(folder(p,'prefix')/f'{j}.json')['body']['events'] for j in [1,2]]
        X[p]=[]
        for j,(x,y) in enumerate(zip(first,second),1):
            family=b.family(y['tactics']);private=any(f'{p}.prefix.{t["round"]}{j}.lemma' in lemmas and not t['shared'] for t in (x,y))
            feat=[(2-int(x['attempted'])-int(y['attempted']))/2, ((x['finish']=='length')+(y['finish']=='length'))/2,
                int(bool(x['error']) and y['error']==x['error']),int(family!=0 and sum(b.family(t['tactics'])==family for t in second)>1),
                int(private),int(family==0),int(x['has_action'] and x['action']==y['action'])]
            require(int(data[p,j]['fold'])==folds[p] and feat==[float(data[p,j][k]) for k in reg['features']],'prefix feature')
            X[p].append(feat)
        Y[p]={}
        for k in range(5):
            action=tuple(sorted(sel['allocation'][p]['mask_order'][:k]))
            Y[p][action]=int(any(f'{p}.on{k}.{r}{i}.full' in certified for r in (3,4,5) for i in S))
    def design(p,mask):
        obs=X[p];mu=[sum(v)/4 for v in zip(*obs)]
        diff=[(sum(obs[i-1][j] for i in mask)-len(mask)*mu[j])*.5 for j in range(7)]
        return [1,*mu,*diff,*[int(len(mask)==k) for k in range(1,5)],*[x*len(mask)/4 for x in mu]]
    def sigmoid(v,beta):return 1/(1+math.exp(-math.fsum(x*y for x,y in zip(v,beta))))
    acts=list(chain.from_iterable(combinations(S,j) for j in range(5)))
    metric=defaultdict(list);residuals=[];err=[];score_count=dec_count=0
    def code(act):return ''.join(map(str,act)) or '-'
    for f in cv['folds']+[dict(validation=[],train_n=n,weights=reg['weights'])]:
        beta=f['weights'];g=[0.]+[8*t for t in beta[1:]];train=[p for p in ps if p not in f['validation']]
        require(len(train)==f['train_n'] and len(g)==26,'test leakage')
        for p in train:
            for act,val in Y[p].items():
                vector=design(p,act);step=sigmoid(vector,beta)-val
                for i,t in enumerate(vector):g[i]+=step*t
        residuals.append(max(map(abs,g)))
        for p in f['validation']:
            pred={k:sigmoid(design(p,k),beta) for k in acts}
            for k,v in pred.items():
                require(abs(v-float(predicted[p,code(k)]['prediction']))<1e-12,'score mismatch');score_count+=1
            err.extend([(pred[k]-y)**2 for k,y in Y[p].items()])
            draw=tuple(sorted(sel['allocation'][p]['mask_order'][:2]));utility=lambda a:pred[a]-.005*len(a)
            pick=max(acts,key=utility)
            expected={'Keep':(),'Reset4':S,'Random2':draw,'Whom':max(sorted(pairs),key=pred.get),
                'When':draw if math.fsum(pred[t] for t in pairs)/6>=pred[()]+.03 else (),
                'Control':pick if utility(pick)>=pred[()]+.03 else ()}
            for tag in names:
                r=decision[p,tag];act=expected[tag];matched=int(act in Y[p]);answer=Y[p].get(act,0)
                w=matched*(math.comb(4,len(act)) if tag in ('Whom','Control') else 1)
                require(code(act)==r['choice'] and w==int(r['w']) and matched==int(r['matched']) and abs(pred[act]-float(r['score']))<1e-12,'choice')
                require(r['observed_win']==(str(answer) if matched else ''),'outcome');dec_count+=1
                metric[tag].append((w,answer,pred[act]))
    require(score_count==2400 and dec_count==900 and max(residuals)<1e-5 and len(err)==750 and abs(math.fsum(err)/750-cv['validation_brier'])<1e-12,'fit residual')
    for label,triples in metric.items():
        vals=cv['policy'][label];weights=[u for u,v,w in triples]
        require(len(triples)==n and sum(t>0 for t in weights)==vals['matched'] and sum(t[1] for t in triples)==vals['solved_on_matches'],'estimates')
        ess=sum(weights)**2/sum(t*t for t in weights) if sum(weights) else 0
        dr=math.fsum(t*y+(1-t)*h for t,y,h in triples)/n
        ips=sum(t*y for t,y,h in triples)/n
        require(max(abs(ess-vals['ess']),abs(ips-vals['ips']),abs(dr-vals['dr']))<1e-12,'policy check')
    out=dict(status='CANDIDATE_ONLY',gate=False,training_blocks=150,folds=5,repeats_used=0,blank_positions=80,heldout_reads=0,heldout_calls=0,
        event_predictors_checked=4200,score_estimates=score_count,decisions=dec_count,calibration_rows=len(err),raw_receipts_rechecked=False,
        score_equations=len(residuals)*26,residuals=residuals,estimator_differences=0,fresh_certificates=fresh,policy=fhash(path/'policy.json'))
    if fresh:put(OUT/'ValidationPartial.json',out)
    print('Candidate verification',score_count,dec_count,len(err),'residual',max(residuals),'fresh',fresh)
if __name__=='__main__':validate('--preview' not in sys.argv)
