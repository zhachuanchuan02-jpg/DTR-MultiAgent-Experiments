"""Statistical path A. Work on whole families, using the first draw for every primary result."""
from design import *
from tables import write_csv
from math import comb
import numpy as np
from collections import defaultdict
NBOOT=20000;BOOTSEED=20261214
def binexact(d):
    w,l=int(sum(x==1 for x in d)),int(sum(x==-1 for x in d));n=w+l
    pos=sum(comb(n,i)for i in range(w,n+1))/2**n
    neg=sum(comb(n,i)for i in range(l,n+1))/2**n
    return dict(wins=w,losses=l,ties=len(d)-n,right=pos,left=neg,two=min(1,2*min(pos,neg)))
class Bootstrap:
    def __init__(self,n):
        self.I=np.random.Generator(np.random.PCG64(BOOTSEED)).integers(0,n,size=(NBOOT,n))
        self.n=n
    def ratio(self,top,bottom=None):
        y=np.array(top,dtype=float);tot=float(y.sum())
        m=np.ones_like(y)if bottom is None else np.array(bottom,dtype=float)
        den=float(m.sum());assert len(y)==self.n and len(m)==self.n
        if not den:return dict(num=tot,den=0.0,mean=None,lo=None,hi=None,valid=0,degenerate=True)
        d=m[self.I].sum(axis=1);ok=d>0
        v=y[self.I].sum(axis=1)[ok]/d[ok];lo,hi=np.quantile(v,[.025,.975])
        return dict(num=tot,den=den,mean=tot/den,lo=float(lo),hi=float(hi),valid=len(v),degenerate=bool(v.min()==v.max()))
    def interaction(self,d):
        v=np.array(d,dtype=int);s=v.sum()
        t=np.count_nonzero(np.abs(v[self.I].sum(axis=1)-s)>=abs(s))
        return (1+int(t))/(NBOOT+1)
def pairs(block):
    records=[]
    for g,ks in [('on',[1,2,3]),('off',[2])]:
        p=block[g+'0'];q=block[g+'4'];y0=p['solved'];y4=q['solved']
        for k in ks:
            trial=block[g+str(k)];yk=trial['solved'];mask=trial['mask']
            keep=[j for j in range(4)if j+1 not in mask]
            control=[p['z'][j] if j in keep else q['z'][j]for j in range(4)]
            combo=max(control)
            row=dict(y0=y0,yk=yk,y4=y4,d0=yk-y0,d4=yk-y4,hold=len(keep),
                S=sum(trial['z'][j]-p['z'][j]for j in keep),Splus=sum(trial['z'][j]>p['z'][j]for j in keep),
                Sminus=sum(trial['z'][j]<p['z'][j]for j in keep),R=yk*(1-y0)*(1-y4),L=(1-yk)*max(y0,y4),
                bothfail=(1-y0)*(1-y4),bothwin=y0*y4,loseboth=(1-yk)*y0*y4,C=combo,comp0=combo-y0,comp4=combo-y4,
                net=yk-combo,gain=yk*(1-combo),harm=combo*(1-yk),any=yk-max(y0,y4),
                path_discord=sum(a!=b for a,b in zip(trial['z'],control)),team_discord=int(combo!=yk))
            assert row['S']==row['Splus']-row['Sminus'] and row['net']==row['gain']-row['harm'] and row['any']==row['R']-row['L']
            assert row['d0']==row['comp0']+row['net']and row['d4']==row['comp4']+row['net']and row['R']<=row['gain']
            records.append((g+str(k),row))
    return dict(records)
def compute(order,repeat_ids,scoring,opportunities):
    n=len(order);b=Bootstrap(n);br=Bootstrap(len(repeat_ids))if repeat_ids else None
    rs={(v['q'],v['arm']):v for v in scoring['runs']};ss=defaultdict(list);op=defaultdict(list)
    for s in scoring['seats']:ss[s['q'],s['arm']].append(s)
    for v in opportunities:op[v['q'],v['arm']].append(v)
    blocks={q:{a:rs[q,a]for a in ARMS}for q in order}
    compare={q:pairs(blocks[q])for q in order}
    indices={q:j for j,q in enumerate(order)}
    dist={};tests={};gamma={};ablation={};repeat_rows=[]
    def save(k,v,den=None):dist[k]=b.ratio(v,den)
    for a in ARMS:
        cells=[rs[q,a]for q in order]
        save('P.'+a,[v['solved']for v in cells])
        metrics=dict(cut=12,attempts=12,complete=12,duplicates=12,safety=12,facts=12,private=12,shared=12,err_hits=12,repeated=12,cross_round=12,same=18,diversity_sum=3,collapse=3,tactics=1,peer=1,peer_new=1,peer_old=1,peer_full=1,own=1,errors=12,wins=12)
        for k,m in metrics.items():save(a+'.'+k,[v[k]for v in cells],[m]*n)
        for k,h in [('same','paired_errors'),('e0hit','e0'),('err_hits','errors')]:
            save(a+'.'+k+'_conditional',[v[k]for v in cells],[v[h]for v in cells])
        if a[-1]!='0':
            d=[x['solved']-rs[q,a[:-1]+'0']['solved']for q,x in zip(order,cells)]
            save(a+'.vs0',d)
        if a[-1] in '123':
            rows0=[compare[q][a]for q in order]
            for k in rows0[0]:
                den=[v['hold']for v in rows0]if k.startswith('S')else [4]*n if k=='path_discord'else None
                save(a+'.'+k,[v[k]for v in rows0],den)
            save(a+'.R_given_double_fail',[v['R']for v in rows0],[v['bothfail']for v in rows0])
            save(a+'.L_given_any_success',[v['L']for v in rows0],[1-v['bothfail']for v in rows0])
    for j in [0,4]:
        key='d'+str(j);a=[compare[q]['on2'][key]for q in order]
        tests[str(j)]=binexact(a)
        d=[x-compare[q]['off2'][key]for x,q in zip(a,order)]
        save('Gamma2'+str(j),d)
        gamma[str(j)]=dict(p=b.interaction(d))
    i,j=sorted(gamma,key=lambda k:gamma[k]['p'])
    gamma[i]['holm']=min(1,2*gamma[i]['p']);gamma[j]['holm']=max(gamma[i]['holm'],gamma[j]['p'])
    for k in ('S','R','L','comp0','comp4','net'):
        save('interaction.'+k,[compare[q]['on2'][k]-compare[q]['off2'][k]for q in order],[2]*n if k=='S'else None)
    for j in '024':save('communication.'+j,[rs[q,'on'+j]['solved']-rs[q,'off'+j]['solved']for q in order])
    # Study balanced within-block contrasts for mixed arms, including each role and physical seat.
    for a in ('on1','on2','on3','off2'):
        for field,level in [('all',0)]+[(k,v)for k in ('seat','role')for v in range(1,5)]:
            group=[[s for s in ss[q,a]if level==0 or s[field]==level]for q in order]
            for flag,name in [(0,'keep'),(1,'reset')]:
                sub=[[s for s in group0 if s['reset']==flag]for group0 in group]
                def count(k):return [sum(s[k]for s in t)for t in sub]
                key=f'{a}.{field}{level}.{name}.'
                save(key+'y',count('y'),list(map(len,sub)))
                if not level:
                    save(key+'continuation',count('route_cont'),count('route_comparable'))
                    save(key+'errors',count('old_hits'),[3*len(t)for t in sub])
            if not level:
                for what in ('y','route_cont','old_hits'):
                    def diff0(v):
                        f=lambda flag:sum(s[what]for s in v if s['reset']==flag)/sum(1 for s in v if s['reset']==flag)
                        return f(0)-f(1)
                    save(a+'.kept_minus_reset.'+what,[diff0(t) for t in group])
    for m in ['board_outside','never_public','strict']:
        for a in list(ARMS)+['all']:
            uu=[[t for aa in (ARMS if a=='all'else [a])for t in op[q,aa] if t[m]]for q in order]
            den=list(map(len,uu));num=[sum(t['used']for t in u)for u in uu];access=[sum(t['accessible']for t in u)for u in uu]
            name='VLR.'+m+'.'+a+'.'
            save(name+'used',num,den);save(name+'reachable',num,access)
            for metric in ('full','first','used_direct'):
                save(name+metric,[sum(t[metric]for t in u)for u in uu],den)
            save(name+'oneholder',[sum(t['used'] for t in u if len(t['holders'])==1)for u in uu],[sum(len(t['holders'])==1 for t in u)for u in uu])
    if br:
        def rpt(q,a):return rs[q,'r'+a]['solved']
        for q in repeat_ids:
            for a in ARMS:
                y=rs[q,a]['solved'];z=rpt(q,a)
                repeat_rows.append(dict(q=q,arm=a,first=y,second=z,flip=int(y!=z),change=z-y))
        for arm in (*ARMS,'all'):
            set0=ARMS if arm=='all'else [arm]
            for k in ('first','second','flip','change'):
                x=[sum(r[k]for r in repeat_rows if r['q']==q and r['arm']in set0)for q in repeat_ids]
                dist['rep.'+arm+'.'+k]=br.ratio(x,[len(set0)]*len(x))
        for policy in ('average','substitute'):
            ys={}
            for a in ARMS:
                v=[]
                for q in order:
                    x=rs[q,a]['solved'];z=rpt(q,a)if q in repeat_ids else x
                    v.append((x+z)/2 if policy=='average'else z)
                ys[a]=np.array(v)
                save(policy+'.'+a,v)
            for j in '04':
                d=ys['on2']-ys['on'+j]
                save(policy+'.d'+j,d);save(policy+'.Gamma2'+j,d-ys['off2']+ys['off'+j])
        for j in '04':
            for typ in ('original','redraw'):
                a0='' if typ=='original'else 'r'
                d=[rs[q,a0+'on2']['solved']-rs[q,a0+'on'+j]['solved']for q in repeat_ids]
                dist['rep.'+typ+'.d'+j]=br.ratio(d)
    result=dict(n=n,repeats=len(repeat_ids),boot=NBOOT,seed=BOOTSEED,primary=max(z['right']for z in tests.values()),mcnemar=tests,gamma=gamma,dist=dist)
    return result,[dict(q=q,arm=a,**x)for q in order for a,x in compare[q].items()],repeat_rows
def main():
    sel=read(D/'selected.json');p=read(D/'plan.json')
    order=[x['id']for x in sel];reps=[q for q,s in zip(order,p['design']['slots'])if s['repeat']]
    calc,paired,rep=compute(order,reps,read(A/'event_score.json'),read(A/'event_use.json')['ops'])
    put(A/'statistics_a.json',calc);write_csv(A/'decomposition.csv',paired);write_csv(A/'resampling.csv',rep)
    write_csv(A/'intervals.csv',[dict(metric=k,**r)for k,r in calc['dist'].items()])
    print('A estimated',len(calc['dist']),'family statistics')
if __name__=='__main__':main()
