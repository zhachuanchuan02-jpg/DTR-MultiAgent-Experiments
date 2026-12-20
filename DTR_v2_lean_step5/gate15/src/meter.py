"""Read-only reconciliation of immediate token counters vs delayed CNY debits."""
from common import *
from decimal import Decimal
from collections import Counter,defaultdict
from datetime import datetime
LOG=ROOT/'logs'
def collect():
    files=sorted((LOG/'calls').glob('*/*/*.json'))
    a=[]
    for p in files:
        x=read(p);u=x['usage'];q=p.parent.parent.name;arm=p.parent.name;r,i=map(int,p.stem.split('.'))
        require(x['model']=='step-5' and x['request_sha']==sha(x['request']),'request integrity')
        z=u.get('cached_tokens',0)
        ceiling=4096
        require(u['total_tokens']==u['prompt_tokens']+u['completion_tokens'] and
                u['completion_tokens']<=x['request']['max_tokens']==ceiling,'token mismatch')
        a.append(dict(q=q,arm=arm,round=r if arm=='prefix' else r+3,seat=i,start=x['utc_start'],end=x['utc_end'],latency_s=x['latency_s'],batch=x['batch'],finish=x['finish'],input=u['prompt_tokens']-z,cache=z,output=u['completion_tokens'],reasoning=u.get('reasoning_tokens',0),tokens=u['total_tokens'],req_sha=x['request_sha']))
    return sorted(a,key=lambda x:x['end'])
def getchanges():
    bills=rows(LOG/'billing.jsonl')
    b=next(x for x in bills if x['label']=='Gate1_5_start')
    split=next((a for a in bills if Decimal(a['delta'])>0),None)
    require(split and split['label']=='F0013.prefix.r1.s1.try0.post' and Decimal(split['delta'])==Decimal('.0666') and split['success_calls']==b['success_calls']+1,'cannot identify prior carry')
    b=dict(b,used=split['used'])
    prev=Decimal('0');incr=[]
    for r in bills[bills.index(split):]:
        v=Decimal(r['used'])-Decimal(b['used'])
        if v!=prev:
            incr.append(dict(t=r['utc'],label=r['label'],calls=r['success_calls']-b['success_calls'],delta=float(v),change=float(v-prev)))
            prev=v
    return incr,b,bills[-1]
def counters(a,b,last):
    return {k:last[k]-b[k]-sum(x[c] for x in a) for k,c in [('total_tokens','tokens'),('output_tokens','output'),('input_tokens','input'),('cache_read_tokens','cache'),('reasoning_tokens','reasoning')]}
def timeline(a=None):
    import numpy as np
    if a is None:a=collect()
    obs,base,last=getchanges()
    print('charge windows',len(obs),'n',len(a),'delta',last['delta'],'tokens (uncached, out, cached)',[sum(x[z] for x in a) for z in ['input','output','cache']])
    print('meter minus API',counters(a,base,last))
    if not obs or not a:return
    X=np.cumsum([[x[k] for k in ('input','output','cache')] for x in a],axis=0)
    y=np.array([r['delta']*1e6 for r in obs])
    price=np.array([7,19,.7])
    for j in range(6):
        b=X@price
        ix=np.array([np.argmin(abs(b[:o['calls']]-o['delta']*1e6)) for o in obs])
        if len(y)>=4:price=np.linalg.lstsq(X[ix],y,rcond=None)[0]
    print('fit only',price.round(4),'max residual CNY',round(abs(X[ix]@price-y).max()/1e6,6))
    for i,k in enumerate(ix):
        if i>=len(ix)-7:
            r=obs[i];print(r['t'][11:19],r['label'],r['calls'],'cost-through?',k+1,r['delta'],'7/19/.7 cumulative',round(float(X[k]@[7,19,.7])/1e6,5),'resid micro',round(float(X[k]@price-y[i])))
    print('responses by arm',dict(Counter(x['arm'] for x in a)))
if __name__=='__main__':timeline()
