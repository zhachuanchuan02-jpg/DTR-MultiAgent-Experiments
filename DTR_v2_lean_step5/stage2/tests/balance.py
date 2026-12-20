"""Additional treatment-blind proof of realized exposure, independent of solver imports."""
from common import *
from tables import write_csv
from collections import Counter
from itertools import combinations
import sys
D=ROOT/'data';L=ROOT/'logs';B=ROOT/'checks'
def get(q,a,j,i):
    r=read(L/'calls'/q/a/f'{j}.{i}.json')
    assert sha(r['request'])==r['request_sha']
    return r['request']
def summary(lines,goal):
    n=len(lines);seats={};roles={}
    for k in (1,2,3):
        seats[k]=[sum(i in row['seats'][:k]for row in lines)for i in (1,2,3,4)]
        roles[k]=[sum(i in row['roles'][:k]for row in lines)for i in (1,2,3,4)]
        if goal:assert seats[k]==roles[k]==[n*k//4]*4
    probs={}
    for key in ('seats','roles'):
        pair=Counter(''.join(str(i)for i in sorted(x[key][:2]))for x in lines)
        probs[key]=dict(pair)
        if goal:assert len(pair)==6 and set(pair.values())=={n//6}
    b=[[sum(t['map'][j]==i for t in lines)for j in range(4)]for i in range(1,5)]
    if goal:assert all(x==n//4 for v in b for x in v)
    return dict(n=n,k_by_seat=seats,k_by_role=roles,k2_pairs=probs,role_vs_seat=b,domain=dict(Counter(t['domain']for t in lines)))
def audit(n):
    cp=read(B/f'checkpoint_{n:02d}.json')
    assert cp['ok']and cp['split']==fhash(D/'split.json')
    log=read(B/f'N{n:02d}Inputs.json')
    assert cp['files'][f'N{n:02d}Inputs.json']==fhash(B/f'N{n:02d}Inputs.json')
    selected=read(D/'selected.json')[:n]
    assert len(selected)==n
    files={(x['id'],x['arm']):x['run_sha']for x in log['items']}
    main=[];more=[];other=Counter()
    for s in selected:
        q=s['id'];seq=[a for (j,a)in files if j==q and a!='prefix']
        assert len(seq)in (8,16)
        assert sorted(seq[:8])==['off0','off2','off4','on0','on1','on2','on3','on4']
        if len(seq)==16:
            assert sorted(seq[8:])==sorted('r'+x for x in seq[:8])
            assert seq[8:]!=['r'+x for x in seq[:8]]
        base=log['origins'][q]
        for t in range(0,len(seq),8):
            orders={};p='r'if t else ''
            for a in seq[t:t+8]:
                path=L/'runs'/q/(a+'.json');assert fhash(path)==files[q,a]
                b=read(path);assert b['origin']==base
                other['bindings']+=1
                k=int(a[-1]);mask=set(b['reset'])
                assert len(mask)==k and sorted(mask)==sorted(s['mask_order'][:k])
                roles=[e['role']for e in b['events']]
                assert roles==s['roles']*3
                if k in orders:assert orders[k]==mask
                orders[k]=mask
                for i in range(1,5):
                    z=get(q,a,1,i)
                    label='Verified facts of your own (local proofs)\n'
                    body=z['messages'][1]['content'].split(label,1)[1].split('Your new FACT id is',1)[0].strip()
                    empty='empty\nPrivate note\nempty\nLast own attempt\nempty\nPrivate Lean feedback\nempty'
                    assert (body==empty)==(i in mask)
                    other['reset_inputs' if i in mask else 'inherited_inputs']+=1
                    if t:
                        y=get(q,a[1:],1,i)
                        assert y.pop('seed')!=z.pop('seed') and y==z
                        other['paired_repeat_inputs']+=1
                        for j in (2,3):assert get(q,a,j,i)['seed']!=get(q,a[1:],j,i)['seed']
                        other['distinct_seeds']+=3
            assert all(orders[j]<orders[j+1]for j in range(4))
            seat=[next(iter(orders[j+1]-orders[j]))for j in range(4)]
            row=dict(q=q,domain=s['domain'],seats=seat,roles=[roles[k-1]for k in seat],map=roles[:4],repeat=int(bool(t)),order=seq[t:t+8])
            (more if t else main).append(row)
    if n==36:
        assert len(more)==12 and other['paired_repeat_inputs']==384 and other['distinct_seeds']==1152
        assert set(Counter(z['domain']for z in more).values())=={3}
        assert other['bindings']==384 and other['reset_inputs']==other['inherited_inputs']==768
    z=dict(ok=True,stage=n,main=summary(main,n==36),redraw=summary(more,n==36),counts=dict(other),checkpoint=fhash(B/f'checkpoint_{n:02d}.json'))
    put(B/f'balance_{n:02d}.json',z)
    if n==36:write_csv(ROOT/'analysis/exposures.csv',main+more)
    print(n,len(more),z['counts'])
if __name__=='__main__':audit(int(sys.argv[1]))
