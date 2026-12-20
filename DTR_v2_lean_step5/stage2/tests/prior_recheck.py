"""Independently rebuild feature and policy decisions from the final, closed receipt graph."""
from common import *
import math,csv,numpy as np,itertools
from rawcodec import raw,decode
from from_receipts import gather
def records(name):
    with (O/(name+'.csv')).open()as f:return list(csv.DictReader(f))
O=ROOT/'analysis/prior'
def check():
    assert __debug__ and read(ROOT/'STAGE2_CLOSED')['closed']
    result=read(O/'prior.json')
    assert result['plan']==fhash(ROOT/'docs/PRIOR_ANALYSIS_PLAN.md')
    sv=read(ROOT/'analysis/receipt_score.json')
    seats={(r['q'],r['seat']):r for r in records('features')}
    runs={(r['q'],r['arm']):r for r in sv['runs']}
    folds=records('predictions');decisions=records('decisions')
    cases=read(ROOT/'data/selected.json')
    assert len(seats)==4*len(cases) and len(folds)==len(seats)*16
    for k in cases:
        q=k['id']
        r=read(ROOT/'logs/runs'/q/'prefix.json')
        ev,_,_,_=gather(q,'prefix',sv['links'],r['events'])
        weights={}
        for i in range(1,5):
            cell=seats[q,str(i)]
            v=[a for a in ev if a['i']==i]
            err=[a['err']for a in v if a['err']]
            rev=sum(s in err[:j] for j,s in enumerate(err))
            peer=sum(any(a['i']!=i and a['err']==s for a in ev)for s in err)
            trunc=sum(t['cut'] for t in v);nf=sum(t['fact']for t in v)
            lag=int(any(v[2]['signature']) and v[2]['signature']==v[1]['signature'])
            stuck=int((v[2]['err']!=None and bool(v[2]['err']) and v[2]['err']==v[1]['err'])or lag)
            cnt=0
            for h in range(1,4):
                decoded=decode(raw(q,'prefix',h,i)['content'])
                cnt+=len(decoded['justify'])+len(decoded['proof'])
            for key,n in dict(recurrence=rev,role=k['roles'][i-1],truncated=trunc,facts=nf,code_chars=cnt,
                     stall=stuck,same_action=lag,peer_errors=peer).items():assert int(cell[key])==n,(q,i,key)
            assert abs(float(cell['log_code'])-math.log(cnt+1))<1e-12
            weights[i]=2*rev+(nf<1)+(peer+trunc)/3+stuck
            assert abs(3*weights[i]-float(cell['score_times3']))<1e-12
            for g in ['on','off']:
                assert int(cell[g+'_gain'])==runs[q,g+'4']['z'][i-1]-runs[q,g+'0']['z'][i-1]
        opts=sorted([p for p in itertools.combinations(range(1,5),2)if min(weights[i] for i in p)>=max(weights[i]for i in weights if i not in p)])
        distinct=set()
        ct=[]
        for rnd in (1,2,3):
            old=len(distinct)
            for t in ev:
                if t['r']==rnd and t['fact']:distinct.add(t['signature'][0].replace(' ',''))
            ct.append(len(distinct)-old)
        repeated=any(u['r']!=v['r']and u['err']and u['err']==v['err']for u,v in itertools.combinations(ev,2))
        last=[x['route']for x in ev[8:] if x['route']not in ('other','')]
        collapse=bool(last and last.count(last[0])==len(last)>=3)
        trg=(sum(ct[1:])==0 and (repeated or collapse))
        for z in [v for v in decisions if v['q']==q]:
            orig='r'if z['draw']=='redraw'else ''
            assert [int(z['new'+str(i)])for i in (1,2,3)]==ct
            assert trg==int(z['trigger']) and collapse==int(z['collapse'])and repeated==int(z['repeated_error'])
            assert json.loads(z['choices'])==[list(v)for v in opts]
            real=tuple(sorted(k['mask_order'][:2]))
            assert abs(float(z['weight'])-(6/len(opts)if real in opts else 0))<1e-12
            assert int(z['adaptive'])==runs[q,orig+('on2'if trg else'on0')]['solved']
    # Augmented least squares, intercept unpenalized. Independently refit all held-out folds.
    errs=[]
    for mod in result['models']:
        key=mod['model'];g=mod['comm']
        names=list(mod['descriptive_slopes'])
        def design(r,k):return float(int(r['role'])==int(k[-1]))if k.startswith('role')else float(r[k])
        X=np.array([[design(v,k)for k in names]for v in seats.values()])
        Y=np.array([int(v[g+'_gain'])for v in seats.values()])
        d=len(names);r0=np.diag([0]+[10.0**.5]*d)
        pred={(v['q'],v['seat']):v for v in folds if v['comm']==g and v['model']==key}
        assert len(pred)==len(seats)
        mse=[]
        for sample in cases:
            mask=np.array([q!=sample['id'] for q,i in seats])
            dev=X[mask].std(axis=0)
            for j,k in enumerate(names):
                if k.startswith('role') or dev[j]==0:dev[j]=1
            X1=np.column_stack([np.ones(len(seats)),(X-X[mask].mean(0))/dev])
            theta=np.linalg.lstsq(np.vstack([X1[mask],r0]),np.r_[Y[mask],np.zeros(d+1)],rcond=None)[0]
            preds=X1[~mask]@theta
            for j,h in zip([k for k,v in zip(seats,mask)if not v],preds):
                errs.append(abs(float(pred[j]['pred'])-h))
                assert abs(float(pred[j]['baseline'])-np.mean(Y[mask]))<1e-12
            mse.extend((preds-Y[~mask])**2)
        assert abs(np.mean(mse)-mod['model_mse'])<1e-12
    assert len(errs)==len(folds)and max(errs)<1e-10
    for k,v in result['policy'].items():
        sample=[r for r in decisions if r['draw']==k];n=len(sample)
        for a,wt in [('target',1.),('blend',.5)]:
            w=[1-wt+wt*float(t['weight'])for t in sample]
            val=sum((u-1)*int(r['half'])for u,r in zip(w,sample))/n
            assert abs(val-v['whom'][a]['contrast']['mean'])<1e-12
            if sum(w):
                sn=sum(u*int(r['half'])for u,r in zip(w,sample))/sum(w)
                assert abs(sn-v['whom'][a]['normalized']['mean'])<1e-12
        assert sum(int(t['adaptive'])for t in sample)==v['when']['all']['adaptive_vs_keep']['x']
    put(O/'check.json',dict(ok=True,seats=len(seats),predictions=len(errs),max_abs_prediction_diff=float(max(errs)),
        decisions=len(decisions),source=fhash(O/'prior.json')))
    print('Offline recalc',len(seats),len(errs),max(errs))
if __name__=='__main__':check()
