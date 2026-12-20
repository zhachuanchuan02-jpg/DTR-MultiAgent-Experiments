from meter import *
import numpy as np
m,b,l=getchanges();obs=[];mx=0
for r in m:
    if r['delta']>mx:obs.append(r);mx=r['delta']
r=collect();z=np.array([[t[k]for k in ('input','output','cache')]for t in r]);s=np.vstack([np.zeros(3),z.cumsum(0)])
a=np.array([7.026377,18.896265,.724626]);t=np.array([w['delta'] for w in obs])*1e6
lim=np.array([w['calls']for w in obs]);tx={w['batch']:w for w in rows(LOG/'batches.jsonl')}
def before(step):
    bb=re.split(r'\.(?:pre|post)(?=\.|$)',step['label'],maxsplit=1)[0]
    return tx[bb]['before']['success_calls']-b['success_calls'] if bb in tx else step['calls']
pre=np.array([before(x)for x in obs])
Y=np.diff(np.r_[0.,t])
def info(cut):
    C=s[cut];X=np.diff(np.vstack([np.zeros(3),C]),axis=0)
    return C,X,X@a-Y
def regression(cut):
    C,X,E=info(cut)
    u=np.linalg.lstsq(X,Y,rcond=None)[0]
    print('beta',u,'max error',np.max(np.abs(X@u-Y)))
if __name__=='__main__':
    print('n',len(m),len(obs),'pre-post span',Counter(lim-pre),'backsteps',sum(x['change']<0 for x in m))
    print('last logged',[(x['label'],x['calls'],x['delta'],x['change'])for x in m[-6:]])
    C,X,E=info(pre);err=C@a-t
    print('gap quantiles',np.quantile(err,[0,.25,.5,.75,1]));print('n above 0.001',sum(np.abs(E)>1000),'above .01',sum(np.abs(E)>10000))
    for i in list(range(0,len(C),25))+[len(C)-1]:
        print(i,obs[i]['t'][11:19],pre[i],lim[i],round(t[i]/1e6,4),round(err[i]),round(E[i]))
    print('largest jumps')
    for i in np.argsort(-abs(E))[:10]:
        print(i,obs[i]['t'][11:19],obs[i]['label'],pre[i],lim[i],round(err[i]),round(E[i]))
