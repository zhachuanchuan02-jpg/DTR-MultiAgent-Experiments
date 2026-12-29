"""Aggregate the CLI receipts with independent definitions and frequency-weighted resampling."""
from rawcodec import B,read_json
import numpy as np
from collections import defaultdict
import itertools,sys,json,math
from scipy.stats import binom
def resampler(n):
    g=np.random.default_rng(20261214)
    samples=g.integers(n,size=n*20000).reshape(20000,n)
    table=1.0*np.array([np.bincount(x,minlength=n)for x in samples])
    assert all(table.sum(1)==n)
    return table
def stats(q,redraw,raw,usage):
    res={};tests={};pval={};n=len(q)
    R=resampler(n);M=resampler(len(redraw))if redraw else None
    def collect(name,terms,repeated=False):
        assert name not in res,name
        y=[];d=[]
        for s in terms:
            if isinstance(s,tuple):
                y.append(s[0]);d.append(s[1])
            else:y.append(s);d.append(1)
        W=M if repeated else R
        a,b=sum(y),sum(d);weights=np.einsum('ij,j->i',W,d)
        ok=weights!=0
        if b:
            values=np.sort(np.einsum('ij,j->i',W,y)[ok]/weights[ok])
            def quantile(f):
                j=f*(len(values)-1);ix=math.floor(j)
                return float(values[ix]+(j-ix)*(values[math.ceil(j)]-values[ix]))
            lo,hi=quantile(.025),quantile(.975);constant=abs(values[-1]-values[0])<1e-13
        else:lo=hi=None;constant=True
        res[name]=dict(num=float(a),den=float(b),mean=float(a/b)if b else None,lo=lo,hi=hi,valid=int(sum(ok)),degenerate=bool(constant))
    arms='on0 on1 on2 on3 on4 off0 off2 off4'.split()
    V={};S=defaultdict(list);L=defaultdict(list)
    for row in raw['runs']:V[row['arm'],row['q']]=row
    for row in raw['seats']:S[row['arm'],row['q']].append(row)
    for row in usage:L[row['arm'],row['q']].append(row)
    def y(a,j):return int(any(z['y']for z in S[a,j]))
    elementary={};listing=[]
    for a in arms:
        collect('P.'+a,(y(a,j)for j in q))
        k=int(a[-1]);g=a[:-1]
        if k:collect(a+'.vs0',(y(a,j)-y(g+'0',j)for j in q))
        for keys,den in [('cut attempts complete duplicates safety facts private shared err_hits repeated cross_round errors wins',12),('same',18),('diversity_sum collapse',3),('tactics peer peer_old peer_new own peer_full',1),('same','paired_errors'),('err_hits','errors'),('e0hit','e0')]:
            for key in keys.split():
                rows=[V[a,j]for j in q];suffix='_conditional'if isinstance(den,str)else ''
                collect(a+'.'+key+suffix,((v[key],v[den]if suffix else den)for v in rows))
        if not 0<k<4:continue
        for j in q:
            seats=S[a,j];first=y(g+'0',j);last=y(g+'4',j);mix=y(a,j)
            artificial=[];changes=[];uneq=0
            for i,member in enumerate(seats):
                original=S[g+('4'if member['reset']else '0'),j][i]['y']
                artificial.append(original)
                uneq+=int(original!=member['y'])
                if not member['reset']:changes.append(member['y']-original)
            c=int(any(artificial));u=int(first or last);diff=mix-c
            s=dict(y0=first,y4=last,yk=mix,hold=len(changes),d4=mix-last,d0=mix-first,
                S=sum(changes),Splus=changes.count(1),Sminus=changes.count(-1),R=int(mix>u),L=int(u>mix),
                bothfail=1-u,bothwin=min(first,last),loseboth=int(first==last==1 and not mix),
                C=c,comp0=c-first,comp4=c-last,net=diff,gain=max(diff,0),harm=max(-diff,0),
                any=mix-u,path_discord=uneq,team_discord=abs(diff))
            elementary[a,j]=s;listing.append(dict(q=j,arm=a,**s))
        for name in s:
            m=4-k if name in ['S','Splus','Sminus']else 4 if name=='path_discord'else 1
            collect(a+'.'+name,((elementary[a,j][name],m)for j in q))
        collect(a+'.R_given_double_fail',((elementary[a,j]['R'],elementary[a,j]['bothfail'])for j in q))
        collect(a+'.L_given_any_success',((elementary[a,j]['L'],1-elementary[a,j]['bothfail'])for j in q))
        for ix in range(9):
            var='all'if ix==0 else 'role'if ix>4 else 'seat';v=ix if ix<5 else ix-4
            for reset,label in enumerate(['keep','reset']):
                key=f'{a}.{var}{v}.{label}.'
                sel=[[z for z in S[a,j] if z['reset']==reset and (var=='all'or z[var]==v)]for j in q]
                collect(key+'y',((sum(x['y']for x in w),len(w))for w in sel))
                if ix==0:
                    collect(key+'continuation',((sum(x['route_cont']for x in w),sum(x['route_comparable']for x in w))for w in sel))
                    collect(key+'errors',((sum(x['old_hits']for x in w),3*len(w))for w in sel))
        for target in ('old_hits','route_cont','y'):
            vals=[]
            for j in q:
                keep=drop=0
                for x in S[a,j]:
                    if x['reset']:drop+=x[target]
                    else:keep+=x[target]
                vals.append(keep/(4-k)-drop/k)
            collect(a+'.kept_minus_reset.'+target,vals)
    for end in '04':
        diff=[y('on2',j)-y('on'+end,j)for j in q];m=diff.count(1);l=diff.count(-1)
        prob=float(binom.sf(m-1,m+l,.5));rev=float(binom.sf(l-1,m+l,.5))
        tests[end]=dict(wins=m,losses=l,ties=n-m-l,right=prob,left=rev,two=min(2*min(prob,rev),1.0))
        gam=[d-y('off2',j)+y('off'+end,j)for d,j in zip(diff,q)]
        collect('Gamma2'+end,gam)
        perturbed=np.einsum('ij,j->i',R,gam);null=sum(gam)
        exceed=int(((perturbed>=null+abs(null))|(perturbed<=null-abs(null))).sum())
        pval[end]=dict(p=(1+exceed)/20001.0)
    low,high=min(t['p']for t in pval.values()),max(t['p']for t in pval.values())
    for end in '04':pval[end]['holm']=min(1.0,max(2*low,pval[end]['p']))
    for metric in ('S','R','L','comp0','comp4','net'):
        collect('interaction.'+metric,((elementary['on2',j][metric]-elementary['off2',j][metric],2 if metric=='S'else 1)for j in q))
    for end in '024':collect('communication.'+end,(y('on'+end,j)-y('off'+end,j)for j in q))
    for m,a in itertools.product(['board_outside','never_public','strict'],arms+['all']):
        key='VLR.'+m+'.'+a+'.'
        sub=[[x for aa in arms if aa==a or a=='all'for x in L[aa,j]if x[m]]for j in q]
        for score in ('used','reachable','full','first','used_direct','oneholder'):
            rows=[]
            for j,u in enumerate(sub):
                if score=='oneholder':u=[x for x in u if len(x['holders'])==1]
                if score=='reachable':u=[x for x in u if x['accessible']]
                k='used'if score in ('reachable','oneholder')else score
                rows.append((sum(x[k]for x in u),len(u)))
            collect(key+score,rows)
    repeated=[]
    if redraw:
        for a in arms+['all']:
            subset=arms if a=='all'else [a]
            buckets=defaultdict(list)
            for j in redraw:
                counts={k:0 for k in ('first','second','flip','change')}
                for aa in subset:
                    y0=y(aa,j);yr=y('r'+aa,j)
                    row=dict(first=y0,second=yr,flip=int(y0!=yr),change=yr-y0)
                    if a!='all':repeated.append(dict(q=j,arm=aa,**row))
                    for k,v in row.items():counts[k]+=v
                for k in counts:buckets[k].append((counts[k],len(subset)))
            for k,t in buckets.items():collect('rep.'+a+'.'+k,t,True)
        for a0,label in [('','original'),('r','redraw')]:
            for j0 in '04':collect(f'rep.{label}.d{j0}',(y(a0+'on2',j)-y(a0+'on'+j0,j)for j in redraw),True)
        for t,label in [(.5,'average'),(1,'substitute')]:
            def mix(a,j):
                return (1-t)*y(a,j)+t*y('r'+a,j)if j in redraw else y(a,j)
            for a in arms:collect(label+'.'+a,(mix(a,j)for j in q))
            for j0 in '04':
                d=[mix('on2',j)-mix('on'+j0,j)for j in q];collect(label+'.d'+j0,d)
                collect(label+'.Gamma2'+j0,(d[k]+mix('off'+j0,j)-mix('off2',j)for k,j in enumerate(q)))
    return dict(n=n,repeats=len(redraw),boot=20000,seed=20261214,primary=max(x['right']for x in tests.values()),mcnemar=tests,gamma=pval,dist=res),listing,repeated
def main():
    raw=read_json(B/'analysis/receipt_score.json');usage=read_json(B/'analysis/receipt_use.json')['ops']
    order=[r['q']for r in raw['runs']if r['arm']=='prefix' and not r['solved']]
    redraw=[r['q']for r in raw['runs']if r['arm']=='ron0']
    result,rows,rep=stats(order,redraw,raw,usage)
    for out,x in [('statistics_b',result),('decomposition_b',rows),('resampling_b',rep)]:
        (B/'analysis'/(out+'.json')).write_text(json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'))+'\n')
    print('B estimated',len(result['dist']),'statistics')
if __name__=='__main__':main()
