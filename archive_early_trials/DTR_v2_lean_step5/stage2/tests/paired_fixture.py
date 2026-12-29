"""Local deterministic arithmetic test only, never persists synthetic observations."""
from design import *
from paired import compute,binexact
import recompute,random,numpy as np
from math import isclose
def main():
    assert binexact([0]*36)['right']==1 and binexact([1]*6)['right']==1/64
    N=12
    labels=list(range(N));rr=[0,1,4,5,7,8]
    rng=random.Random(900);scores=dict(seats=[],runs=[]);op=[];des=layout(list(qmap().values()))
    for j,slot in zip(labels,des['slots']):
        for a0 in ARMS:
            for a in ([a0,'r'+a0] if j in rr else [a0]):
                z=[rng.randrange(2)for i in range(4)]if j%4 else [0]*4
                mask=slot['masks'][a0]
                g={v:rng.randrange(3)for v in 'cut attempts complete duplicates safety facts private shared err_hits repeated cross_round same diversity_sum collapse tactics peer peer_old peer_new peer_full own errors wins paired_errors e0hit e0'.split()}
                g['e0']=g['e0hit']=0
                scores['runs'].append(dict(q=j,arm=a,z=z,mask=mask,solved=max(z),**g))
                for i in range(4):
                    scores['seats'].append(dict(q=j,arm=a,seat=i+1,role=slot['role_of_seat'][i],reset=int(i+1 in mask),y=z[i],route_comparable=1,route_cont=rng.randrange(2),old_hits=rng.randrange(4)))
                if j%3==0:
                    op.append(dict(q=j,arm=a,group='case',holders=[1],accessible=int(1 not in mask),board_outside=1,never_public=int(j%2==0),strict=0,used=int(1 not in mask),used_direct=int(1 not in mask),full=0,first=0))
    x,x1,x2=compute(labels,rr,scores,op);y,y1,y2=recompute.stats(labels,rr,scores,op)
    key=lambda k:(k['q'],k['arm'])
    assert sorted(x1,key=key)==sorted(y1,key=key)and sorted(x2,key=key)==sorted(y2,key=key)
    assert x['primary']==y['primary'] and x['mcnemar']==y['mcnemar'] and x['gamma']==y['gamma']
    assert set(x['dist'])==set(y['dist'])
    errors=[]
    for k,u in x['dist'].items():
        for i,v in u.items():
            w=y['dist'][k][i]
            if v!=w and (isinstance(v,bool)or not isclose(v,w,abs_tol=1e-12)):errors.append((k,i,v,w))
    print('fixture only',len(x['dist']),'estimates',len(errors),'disagreements',errors[:3]);assert not errors
if __name__=='__main__':main()
