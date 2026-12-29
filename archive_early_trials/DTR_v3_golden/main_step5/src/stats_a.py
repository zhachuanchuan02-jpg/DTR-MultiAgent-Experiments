"""Layer 4, path A. Event files and the cash allocation stream, problem by problem."""
from common import *
import numpy as np
SEED=20261215;BOOT=20000
MONEY=10**10
TOK=('prompt_tokens','uncached','cached','completion_tokens','reasoning_tokens','total_tokens','nonreasoning_output','output_plus_reason_literal','cl100k_input','cl100k_output')
FIELDS=(*TOK,'cash_units','accrued_units','ms','calls')
CATEGORIES={'algebra':'ring ring_nf linear_combination field_simp polyrith','arithmetic':'nlinarith linarith omega norm_num interval_cases decide positivity',
'structure':'rcases cases induction by_cases constructor obtain ext','rewriting':'simp simp_all simpa rw rwa unfold change subst',
'apply':'exact apply refine exact_mod_cast','search':'grind aesop tauto'}
TAGS={t:k for k,v in CATEGORIES.items() for t in v.split()}
def route(tokens):return next((TAGS[x] for x in tokens if x in TAGS),'other' if tokens else '')
def exact_stat(d):
    w=d.count(1);l=d.count(-1);n=w+l
    right=sum(math.comb(n,j) for j in range(w,n+1))/2**n
    left=sum(math.comb(n,j) for j in range(l,n+1))/2**n
    return [w,l,len(d)-n,right,min(1,2*min(left,right))]
def percentile(x):return [float(v) for v in np.quantile(x,[.025,.975])]
def ratio_book(x):
    w=x['solved']
    return dict(rate=ratio(w,x['n']),per_million_total=ratio(10**6*w,x['total_tokens']),per_million_output=ratio(10**6*w,x['completion_tokens']),
         per_million_literal=ratio(10**6*w,x['output_plus_reason_literal']),per_yuan=ratio(MONEY*w,x['accrued_units']),per_cash_yuan=ratio(MONEY*w,x['cash_units']))
def exports(rows):
    for source in rows:
        d={}
        for k,v in source.items():
            if k.endswith('_units'):d[k[:-6]+'_cny']=format(D(v)/MONEY,'.10f')
            else:d[k]=v
        yield d
def columnsum(xs):
    return {k:sum(x[k] for x in xs) for k in FIELDS}
def accumulate_data():
    inputs=defaultdict(list)
    for x in csvrows(ANA/'calls.csv'):
        if x['valid']=='1':inputs[x['p'],x['arm'],int(x['r'])].append(x)
    times={(x['p'],x['arm'],int(x['r'])):x for x in csvrows(ANA/'chronology.csv')}
    qs=read(DATA/'plan.json')['body']['questions']
    all_round=[];all_arms=[];rmap={};track=[];strat=[];usage={};old={}
    for p,a in all_experiments():
        raw=block(p,a);rows3=[];prefix=a=='prefix'
        if prefix:old[p]=raw['events']
        prior=old[p]
        old_errors={k for k,n in Counter(e['error'] for e in prior if e['error']).items() if n>=2}
        indices=([1,2] if prefix else [3,4,5])
        first=None;control=Counter();seen_errors=set()
        for rr,r in enumerate(indices,1):
            events=[y for y in raw['events'] if y['round']==r]
            data=inputs[p,a,r];c=times[p,a,r]
            require(len(events)==len(data)==4,'incomplete synchronized round')
            won=int(any(e['verified'] for e in events))
            if won and first is None:first=rr
            u={k:sum(int(x[k]) for x in data) for k in TOK}
            u['cash_units']=sum(int(D(x['cash_cny'])*MONEY) for x in data)
            u['accrued_units']=sum(int(D(x['accrued_cny'])*MONEY) for x in data)
            u.update(ms=round(float(c['total'])*1000),calls=4)
            y=dict(p=p,source=qs[p]['source_id'],domain=qs[p]['domain'],phase=phase(a),arm=a,round=r,within=rr,
                   solved=won,successes=sum(x['verified'] for x in events),**u)
            rows3.append(y);all_round.append(y)
            if not prefix:
                tags=[route(x['tactics']) for x in events if x['tactics']]
                n_t=len({t for e in events for t in e['tactics']})
                er=[x['error'] for x in events if x['error']]
                control.update(families=len(set(tags)),tactics=n_t,tagged=len(tags),collapsed=int(len(tags)>=3 and len(set(tags))==1),
                    simultaneous=sum(a0==a1 for a0,a1 in combinations(er,2)),errors=len(er),old_errors=sum(x in old_errors for x in er),
                    earlier=sum(x in seen_errors for x in er),truncated=sum(x['finish']=='length' for x in events),attempts=sum(x['attempted'] for x in events))
                seen_errors.update(er)
        end=first or len(indices)
        value=dict(p=p,source=qs[p]['source_id'],domain=qs[p]['domain'],phase=phase(a),arm=a,solved=int(first is not None),first=end if first else 0,
              mask=''.join(str(i) for i in raw['reset']),**columnsum(rows3),**{'deploy_'+k:v for k,v in columnsum(rows3[:end]).items()})
        all_arms.append(value);rmap[p,a]=rows3
        if not prefix:
            success=[];position={}
            for i in S:
                e=[v for v in raw['events'] if v['seat']==i]
                before=route(prior[4+i-1]['tactics']);after=route(e[0]['tactics'])
                live=int(i not in raw['reset'])
                label='keep' if live else 'reset'
                z=int(any(x['verified'] for x in e));success.append(z)
                comp=int(bool(before and after));same=int(comp and before==after)
                control[label+'_comparable']+=comp;control[label+'_same']+=same;control[label+'_n']+=1;control[label+'_success']+=z
                control['repeat_error']+=sum(bool(x['error']) and x['error']==y['error'] for x,y in zip(e,e[1:]))
                position[i]=dict(seat=i,role=e[0]['role'],kept=live,won=z,before=before,after=after,comparable=comp,same=same)
                track.append(dict(p=p,arm=a,**position[i]))
            strat.append(dict(p=p,arm=a,**control))
            value['z']=''.join(str(x) for x in success)
        else:
            value['z']=''.join(str(int(any(e['verified'] and e['seat']==i for e in raw['events']))) for i in S)
        usage[p,a]=value
    table(ANA/'rounds.csv',exports(all_round))
    table(ANA/'arms.csv',exports(all_arms))
    fields=['p','arm']+sorted(set().union(*(x.keys() for x in strat))-{'p','arm'})
    table(ANA/'strategy_by_arm.csv',[{k:y.get(k,0) for k in fields} for y in strat],fields)
    table(ANA/'seats.csv',track)
    qsum=[]
    for p in qs:
        q=[x for x in all_arms if x['p']==p];first=q[0];main=[x for x in q if x['phase']=='main'];rep=[x for x in q if x['phase']=='repeat']
        d=dict(p=p,source=qs[p]['source_id'],domain=qs[p]['domain'],prefix_solved=first['solved'],admitted=int(bool(main)),repeated=int(bool(rep)),
            main_solved=sum(x['solved'] for x in main) if main else None,**columnsum(q))
        for tag,xs in [('prefix',[first]),('main',main),('repeat',rep)]:
            for k,v in columnsum(xs).items():d[tag+'_'+k]=v
        qsum.append(d)
    table(ANA/'questions.csv',exports(qsum))
    require(sum(y['total_tokens'] for y in qsum)==read(ANA/'BillingAudit.json')['A']['counts']['token_totals'][-1],'all tokens')
    return usage,rmap,strat,all_arms
def measures(u,prev,arm):
    g=arm[:-1];k=int(arm[-1])
    a,b,c=[u[prev+x] for x in (g+'0',arm,g+'4')]
    y0,yk,y4=a['solved'],b['solved'],c['solved']
    mask={int(v) for v in b['mask']};keep=set(S)-mask
    require(len(mask)==k,'reset count')
    d=[int(b['z'][j-1])-int(a['z'][j-1]) for j in keep]
    combo=max(int((a if j in keep else c)['z'][j-1]) for j in S)
    R=yk*(1-y0)*(1-y4);L=(1-yk)*max(y0,y4)
    result=dict(hold=len(d),S=sum(d),Splus=d.count(1),Sminus=d.count(-1),R=R,L=L,bothfail=(1-y0)*(1-y4),bothwin=y0*y4,
       C=combo,comp0=combo-y0,comp4=combo-y4,net=yk-combo,gain=yk*(1-combo),harm=combo*(1-yk),d0=yk-y0,d4=yk-y4)
    require(R-L==yk-max(y0,y4) and result['comp0']+result['net']==yk-y0 and result['comp4']+result['net']==yk-y4,'decomposition')
    return result
def run():
    adm=selection();ids=adm['selected'];repeat=adm['repeated'];n=len(ids)
    require(n>0,'no eligible subjects')
    u,rmap,strat,allarms=accumulate_data()
    Y={p:{a:u[p,a]['solved'] for a in ARMS} for p in ids}
    Y2={p:{a:u[p,'rep_'+a]['solved'] for a in ARMS} for p in repeat}
    avg2={p:{a:Y[p][a]+(Y2[p][a] if p in Y2 else Y[p][a]) for a in ARMS} for p in ids}
    base2=int(2*statistics.median([u[p,'on0']['total_tokens'] for p in ids]))
    out={'median_times_2':base2,'n':n,'repeat_n':len(repeat),'curves':{},'cuts':{},'strategy':{},'mechanism':{},'flip':{},'domain':{},'account':{}}
    curves=[];cuts=[];mechanisms=[];repdata=[];pairs=[]
    for h in ('prefix','main','repeat'):
        x=[t for t in allarms if t['phase']==h]
        out['account'][h]=dict(n=len(x),solved=sum(t['solved'] for t in x),**columnsum(x))
    strategy_fields=sorted(set(k for x in strat for k in x if k not in ('p','arm')))
    for a in ARMS:
        for grp,who,name in [('main',ids,a),('repeat',repeat,'rep_'+a)]:
            xs=[u[p,name] for p in who]
            for mode in ('full','deploy'):
                v={k:sum(x[('' if mode=='full' else 'deploy_')+k] for x in xs) for k in FIELDS}
                v.update(n=len(xs),solved=sum(x['solved'] for x in xs))
                v.update(ratio_book(v))
                out['curves'][grp+'/'+a+'/'+mode]=v
                curves.append(dict(group=grp,arm=a,mode=mode,**v))
            sel=[x for x in strat if x['arm']==name]
            out['strategy'][grp+'/'+a]={k:sum(x.get(k,0) for x in sel) for k in strategy_fields}
        for pct in (50,75,100,125):
            cap=base2*pct//200;z=Counter(dict(n=n,cap=cap,solved=0,rounds=0,spent=0,started=0,complete=0))
            for p in ids:
                amount=nr=sol=0
                for r in rmap[p,a]:
                    if amount+r['total_tokens']>cap:break
                    nr+=1;amount+=r['total_tokens'];sol=max(sol,r['solved'])
                z.update(solved=sol,rounds=nr,spent=amount,started=int(nr>0),complete=int(nr==3))
            out['cuts'][a+'/'+str(pct)]=dict(z)
            cuts.append(dict(arm=a,percent=pct,rate=z['solved']/n,**z))
        test=exact_stat([Y2[p][a]-Y[p][a] for p in repeat])
        flip=dict(up=test[0],down=test[1],same=test[2],flip=test[0]+test[1],averaged_twice=sum(avg2[p][a] for p in ids),first=sum(Y[p][a] for p in repeat),second=sum(Y2[p][a] for p in repeat))
        out['flip'][a]=flip;repdata.append(dict(arm=a,**flip))
    qmap=read(DATA/'plan.json')['body']['questions']
    for d in DOMAIN:
        which=[p for p,x in qmap.items() if x['domain']==d];included=[p for p in which if p in ids]
        out['domain'][d]=dict(n=len(which),eligible=sum(not u[p,'prefix']['solved'] for p in which),selected=len(included),dead=sum(not max(Y[p].values()) for p in included),
            full=sum(min(Y[p].values()) for p in included),**{a:sum(Y[p][a] for p in included) for a in ARMS})
    out['distribution']=[sum(sum(Y[p].values())==i for p in ids) for i in range(11)]
    for p in ids:
        uu={a:t for (j,a),t in u.items() if p==j}
        for pre in (['','rep_'] if p in repeat else ['']):
            for a in MID:mechanisms.append(dict(p=p,arm=pre+a,**measures(uu,pre,a)))
    table(ANA/'decomposition.csv',mechanisms)
    for a in MID:
        for pre in ('','rep_'):
            lines=[x for x in mechanisms if x['arm']==pre+a]
            v={k:sum(x[k] for x in lines) for k in mechanisms[0] if k not in ('p','arm')}
            v.update(n=len(lines),S_keep=ratio(v['S'],v['hold']))
            out['mechanism'][pre+a]=v
    for mode,sc in [('first',Y),('second',Y2)]:
        for p,vals in sc.items():pairs.append(dict(p=p,group=mode,domain=qmap[p]['domain'],**vals,wins=sum(vals.values())))
    for p in ids:
        pairs.append(dict(p=p,group='family_average',domain=qmap[p]['domain'],**{a:avg2[p][a]/2 for a in ARMS},wins=sum(avg2[p].values())/2))
    table(ANA/'matrix.csv',pairs);table(ANA/'curves.csv',exports(curves));table(ANA/'equal_tokens.csv',cuts);table(ANA/'flip.csv',repdata)
    table(ANA/'mechanism.csv',[dict(arm=k,**v) for k,v in out['mechanism'].items()])
    table(ANA/'strategy.csv',[dict(arm=k,**v) for k,v in out['strategy'].items()])
    contrasts={j:exact_stat([Y[p]['on2']-Y[p]['on'+j] for p in ids]) for j in ('0','4')}
    out['exact']=contrasts;out['primary']=max(v[3] for v in contrasts.values())
    rng=np.random.Generator(np.random.PCG64(SEED));idx=rng.integers(0,n,size=(BOOT,n))
    def boot(d,scale=1):
        b=np.array(d,dtype=np.int64);total=int(b.sum())
        sums=b[idx].sum(axis=1)
        lo,hi=percentile(sums/(scale*n))
        return dict(estimate=total/(scale*n),lo=lo,hi=hi,constant=int(sums.min()==sums.max()),
               p=(1+int((abs(sums-total)>=abs(total)).sum()))/(BOOT+1))
    for key,ss,scale in [('gamma',Y,1),('gamma_avg',avg2,2)]:
        gl={}
        for i in '123':
            for j in '04':
                d=[ss[p]['on'+i]-ss[p]['on'+j]-ss[p]['off'+i]+ss[p]['off'+j] for p in ids]
                gl[i+j]=boot(d,scale)
        cur=0.
        for rank,k in enumerate(sorted(gl,key=lambda k:(gl[k]['p'],k))):
            cur=max(cur,min(1.,gl[k]['p']*(6-rank)));gl[k]['holm']=cur
        out[key]=gl
    out['primary_avg']={j:boot([avg2[p]['on2']-avg2[p]['on'+j] for p in ids],2) for j in '04'}
    table(ANA/'gamma.csv',[dict(group=k,contrast=j,**x) for k in ('gamma','gamma_avg') for j,x in out[k].items()])
    put(AUDIT/'statsA.json',out);signal('stats A complete',n,len(repeat))
if __name__=='__main__':run()
