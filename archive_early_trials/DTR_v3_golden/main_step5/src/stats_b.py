"""Second statistical route. Read-only SQLite replies, clean kernel verdicts, and rank-based reallocation.
No path A score, arm, curve, cost-by-call or summary table is used to construct an estimate.
"""
from common import *
from fractions import Fraction
from replay import parse
import numpy as np
from scipy.stats import rankdata
from decimal import ROUND_HALF_EVEN
NAMES=['prompt_tokens','uncached','cached','completion_tokens','reasoning_tokens','total_tokens','nonreasoning_output','output_plus_reason_literal','cl100k_input','cl100k_output','cash_units','accrued_units','ms','calls']
WORDS=set('exact apply simp_all simp simpa aesop omega ring_nf ring linarith nlinarith norm_num field_simp rw rwa have calc rcases cases by_cases constructor induction positivity gcongr decide grind interval_cases ext push_cast norm_cast convert refine use contradiction by_contra obtain unfold tauto polyrith linear_combination exact_mod_cast funext congr subst rfl intro change specialize left right'.split())
FAM=[set(x.split()) for x in ['ring ring_nf linear_combination field_simp polyrith','nlinarith linarith omega norm_num interval_cases decide positivity','rcases cases induction by_cases constructor obtain ext','simp simp_all simpa rw rwa unfold change subst','exact apply refine exact_mod_cast','grind aesop tauto']]
def tactics(s):
    v=re.sub(r'--[^\n]*','',s)
    return [t for t in re.findall(r'(?<![\w.])([a-z_]+)\b',v) if t in WORDS]
def family(seq):
    for t in seq:
        for j,g in enumerate(FAM,1):
            if t in g:return j
    return 7 if seq else 0
def errhash(error,code):
    if not error or not code or any(x in error for x in ('forbidden','empty or oversize')):return None
    ln=re.search(r'<input>:([0-9]+):[0-9]+:',error)
    offset=int(ln.group(1))-3 if ln else 0
    lines=code.splitlines();line=lines[offset] if 0<=offset<len(lines) else lines[0]
    kind=next(iter(tactics(line) or tactics(code)),'other')
    msg=re.split(r'error(?:\([^)]*\))?:\s*',error,maxsplit=1)[-1].split('\n',1)[0]
    msg=re.sub(r'<input>:[0-9:]+|\b(?:h\w*|[a-z])\b|[✝†]\w*','_',msg).strip()[:110]
    ids=re.findall(r'\b(?:[A-Z]\w*\.\w+|\d+)\b',line)[:4]
    return '|'.join((msg,kind,','.join(ids)))
def recover_money(c):
    data=list(c.execute("select id, prompt, cached, completion from usage join (select id uid,end from seats where status='ok') on usage.id=uid order by end,id"))
    amounts=csvrows(AUDIT/'windows_sql.csv');cash={}
    tail=D(read(AUDIT/'ledgerB.json')['unposted_estimate'])
    if int(amounts[-1]['last'])<len(data):
        amounts.append(dict(first=int(amounts[-1]['last'])+1,last=len(data),inc=str(tail),id=0))
    for z in amounts:
        chunk=data[int(z['first'])-1:int(z['last'])]
        # Fractions in integer micro-rate units. Round cumulative allocations to nearest even.
        prices=[(b-d)*7026377+d*724626+e*18896265 for _,b,d,e in chunk]
        amount=int(D(z['inc'])*10**10)
        denom=sum(prices);last=0
        for row,w in zip(chunk,accumulate(prices)):
            target=round(Fraction(amount*w,denom))
            cash[row['id']]=[target-last if int(z['id']) else 0,target-last]
            last=target
        require(last==amount,'cost precision B')
    require(len(cash)==len(data),'coverage B')
    return cash
def raw():
    c=dbopen();win={x['tag'] for x in rows(AUDIT/'certified.jsonl') if x['tag'].endswith('.full')}
    money=recover_money(c)
    first_sent={(v[0],v[1],v[2]):v[3] for v in c.execute("select p,arm,r,min(json_extract(answer,'$.utc_start')) from seats group by p,arm,r")}
    summary=defaultdict(lambda:np.zeros((3,len(NAMES)),dtype='int64'));z=defaultdict(lambda:np.zeros((3,4),dtype='int64'))
    raw_text={};seen=set()
    for x in c.execute("""select s.id,s.p,s.arm,s.r,s.i,s.answer,u.visible_in,u.visible_out
          from seats s join usage u on u.id=s.id where status='ok' order by s.id"""):
        p,a,r,i=x['p'],x['arm'],x['r'],x['i']
        step=r-1 if a=='prefix' else r-3
        key=p,a,r,i;require(key not in seen,'duplicate response');seen.add(key)
        y=json.loads(x['answer']);u=y['usage']
        h=next((u[k] for k in ['cached_tokens','prompt_cache_hit_tokens','cache_read_input_tokens'] if k in u),0)
        b=u['prompt_tokens'];t=u['completion_tokens'];g=u.get('reasoning_tokens',0)
        summary[p,a][step]+=np.array([b,b-h,h,t,g,b+t,t-g,t+g,x['visible_in'],x['visible_out'],*money[x['id']],0,1])
        z[p,a][step,i-1]=int(f'{p}.{a}.{r}{i}.full' in win)
        code=parse(y['content'])['proof']
        raw_text[key]=(code,tactics(code),y['finish'])
    c.close()
    per=defaultdict(Counter);prior={};previous={};keepmap={}
    for p,a in all_experiments():
        erows=[];families=[];history=set()
        for j,r in enumerate([1,2] if a=='prefix' else [3,4,5]):
            data=read(folder(p,a)/f'{r}.json')['body'];tt=data['times']
            elapsed=dt(tt['verified'])-min(dt(first_sent[p,a,r]),dt(tt['begin']))
            summary[p,a][j,NAMES.index('ms')]=elapsed//datetime.timedelta(milliseconds=1)
            fam=[];uniq=set();E=[]
            for i in S:
                event=data['events'][i-1]
                code,words,finish=raw_text[p,a,r,i]
                fam.append(family(words));uniq.update(words)
                err=errhash(event['full'].get('error'),code)
                require(err==event['error'] and words==event['tactics'],'B parser disagreement')
                E.append(err)
                if a!='prefix':
                    per[a]['truncated']+=int(finish=='length');per[a]['attempts']+=int(bool(code))
            erows.append(E);families.append(fam)
            if a!='prefix':
                E0=[v for v in E if v]
                count=Counter(E0)
                per[a].update(dict(families=len(set(fam)-{0}),tactics=len(uniq),tagged=sum(bool(x) for x in fam),collapsed=int(fam.count(0)<=1 and len(set(fam)-{0})==1),
                    simultaneous=sum(v*(v-1)//2 for v in count.values()),errors=len(E0),old_errors=sum(x in prior[p] for x in E0),
                    earlier=sum(x in history for x in E0)))
                history.update(E0)
        if a=='prefix':
            prior[p]={k for k,n in Counter(v for row in erows for v in row if v).items() if n>1};previous[p]=families[-1]
        else:
            for i in range(4):
                h='reset' if i+1 in keepmap[p][:int(a[-1])] else 'keep'
                before=previous[p][i];after=families[0][i]
                per[a][h+'_n']+=1;per[a][h+'_success']+=int(z[p,a][:,i].any())
                per[a][h+'_same']+=int(before!=0 and before==after)
                per[a][h+'_comparable']+=int(min(before,after)>0)
                per[a]['repeat_error']+=sum(int(bool(erows[j][i]) and erows[j][i]==erows[j+1][i]) for j in range(2))
        if a=='prefix' and not keepmap:keepmap={k:v['mask_order'] for k,v in selection()['allocation'].items()}
    labels=['tagged','families','tactics','collapsed','simultaneous','errors','old_errors','earlier','truncated','attempts','repeat_error']+[h+'_'+k for k in ['same','comparable','n','success'] for h in ['keep','reset']]
    strategy={phase(a)+'/'+core(a):{lab:per[a][lab] for lab in labels} for a in per}
    return summary,z,strategy,money
def exact(delta):
    x=list(map(int,delta));p=x.count(1);q=x.count(-1);n=p+q
    choose=1;cdf=[0]
    for i in range(0,n+1):
        cdf.append(cdf[-1]+choose)
        choose=choose*(n-i)//(i+1)
    right=Fraction(cdf[q+1],2**n);left=Fraction(cdf[p+1],2**n)
    return [p,q,len(x)-n,float(right),float(min(1,2*min(right,left)))]
def costs(X,W,mode):
    stop=np.argmax(np.column_stack([W,np.ones(len(W),dtype=bool)]),axis=1)
    included=np.arange(3)[None,:]<=stop[:,None]
    if mode=='deploy':X=X*included[:,:,None]
    total=dict(zip(NAMES,map(int,X.sum(axis=(0,1)))));wins=int(W.any(axis=1).sum())
    def eff(v,mul):return float(Fraction(wins*mul,v)) if v else None
    return dict(**total,n=len(W),solved=wins,rate=eff(len(W),1),per_million_total=eff(total['total_tokens'],1000000),
       per_million_output=eff(total['completion_tokens'],1000000),per_million_literal=eff(total['output_plus_reason_literal'],1000000),
       per_yuan=eff(total['accrued_units'],10**10),per_cash_yuan=eff(total['cash_units'],10**10))
def run():
    m=selection();ids=m['selected'];n=len(ids);rep=m['repeated'];q=read(DATA/'plan.json')['body']['questions']
    units,win,strategy,cost=raw()
    qidx={p:i for i,p in enumerate(ids)};ai={a:i for i,a in enumerate(ARMS)}
    base2=int(np.median([units[p,'on0'][:,5].sum() for p in ids])*2)
    out={'median_times_2':base2,'n':n,'repeat_n':len(rep),'curves':{},'cuts':{},'strategy':strategy,'mechanism':{},'flip':{},'domain':{},'account':{}}
    for ph in ['prefix','main','repeat']:
        ks=[k for k in units if phase(k[1])==ph]
        sums=np.sum(np.array([units[k] for k in ks],dtype='int64').reshape(-1,len(NAMES)),axis=0)
        out['account'][ph]=dict(n=len(ks),solved=sum(int(win[k].any()) for k in ks),**dict(zip(NAMES,map(int,sums))))
    for group,ps,pre in [('main',ids,''),('repeat',rep,'rep_')]:
        matrix=np.array([[win[p,pre+a] for a in ARMS] for p in ps]).reshape(len(ps),10,3,4)
        Z=matrix.max(axis=2);Y=Z.max(axis=2)
        if group=='main':main=Y
        else:dup=Y
        for j,a in enumerate(ARMS):
            X=np.array([units[p,pre+a] for p in ps]).reshape(len(ps),3,len(NAMES));W=matrix[:,j].max(axis=2)
            for mode in ('full','deploy'):out['curves'][group+'/'+a+'/'+mode]=costs(X,W,mode)
            if pre=='': 
                T=X[:,:,5].cumsum(axis=1)
                for pct in (50,75,100,125):
                    cap=int(base2*pct/200);covered=T<=cap
                    out['cuts'][a+'/'+str(pct)]=dict(n=len(ps),cap=cap,solved=int((covered*W).any(axis=1).sum()),
                        rounds=int(covered.sum()),spent=int((covered*X[:,:,5]).sum()),started=int(covered.any(axis=1).sum()),complete=int(covered.all(axis=1).sum()))
            if a in MID:
                k=j%5;s0=j-k;s4=s0+4
                flags=np.array([[int(i in m['allocation'][p]['mask_order'][:k]) for i in S] for p in ps]).reshape(len(ps),4)
                preserved=(Z[:,j]-Z[:,s0])*(1-flags)
                base=Y[:,s0];now=Y[:,j];full=Y[:,s4]
                combo=np.maximum(flags*Z[:,s4],(1-flags)*Z[:,s0]).max(axis=1)
                def amt(x):return int(x.sum())
                score=dict(hold=amt(1-flags),S=amt(preserved),Splus=amt(preserved==1),Sminus=amt(preserved==-1),n=len(ps),
                    R=amt(now>np.maximum(base,full)),L=amt(now<np.maximum(base,full)),bothfail=amt((base+full)==0),bothwin=amt((base+full)==2),
                    C=amt(combo),comp0=amt(combo)-amt(base),comp4=amt(combo)-amt(full),net=amt(now)-amt(combo),
                    gain=amt(now>combo),harm=amt(now<combo),d0=amt(now)-amt(base),d4=amt(now)-amt(full))
                score['S_keep']=score['S']/score['hold'] if score['hold'] else None
                out['mechanism'][pre+a]=score
    rr=[qidx[p] for p in rep];avg=2*main.copy();avg[rr]=main[rr]+dup
    for j,a in enumerate(ARMS):
        x=main[rr,j];y=dup[:,j]
        out['flip'][a]=dict(up=int(sum(y>x)),down=int(sum(x>y)),same=int(sum(x==y)),flip=int(sum(x!=y)),
             averaged_twice=int(avg[:,j].sum()),first=int(x.sum()),second=int(y.sum()))
    for d in DOMAIN:
        ps=[p for p in q if q[p]['domain']==d];js=[j for j,p in enumerate(ids) if p in ps]
        g=main[js];summary=dict(zip(ARMS,map(int,g.sum(axis=0))))
        out['domain'][d]=dict(n=len(ps),eligible=sum(not win[p,'prefix'].any() for p in ps),selected=len(js),
                         dead=int((g.sum(axis=1)==0).sum()),full=int((g.sum(axis=1)==10).sum()),**summary)
    out['distribution']=np.bincount(main.sum(axis=1),minlength=11).tolist()
    out['exact']={str(j):exact(main[:,2]-main[:,j]) for j in [0,4]}
    out['primary']=max(out['exact'][j][3] for j in '04')
    # Multinomial count matrix from an independent categorical implementation of
    # the same PCG64 resamples. No path A vector or paired contrast is required.
    ix=np.random.default_rng(20261215).choice(n,(20000,n))
    freq=np.stack([np.bincount(z,minlength=n) for z in ix])
    def boot(t,div):
        reference=int(t.sum());y=freq@t
        qlo,qhi=np.percentile(y/(n*div),[2.5,97.5])
        tails=int(np.sum((y<=reference-abs(reference))|(y>=reference+abs(reference))))
        return dict(estimate=reference/(n*div),lo=float(qlo),hi=float(qhi),constant=int(np.ptp(y)==0),p=(tails+1)/20001)
    for name,Y,div in [('gamma',main,1),('gamma_avg',avg,2)]:
        G=Y[:,:5]-Y[:,5:]
        vals={str(i)+str(j):boot(G[:,i]-G[:,j],div) for i in (1,2,3) for j in (0,4)}
        sortedkeys=sorted(vals,key=lambda k:vals[k]['p'])
        adj=np.minimum(1,np.maximum.accumulate(np.arange(6,0,-1)*np.array([vals[k]['p'] for k in sortedkeys])))
        for k,v in zip(sortedkeys,adj):vals[k]['holm']=float(v)
        out[name]=vals
    out['primary_avg']={str(j):boot(avg[:,2]-avg[:,j],2) for j in (0,4)}
    # Independent reallocation must match all individual successful calls.
    for row in csvrows(ANA/'calls.csv'):
        if row['valid']=='1':
            require(cost[int(row['id'])]==[int(D(row[t])*10**10) for t in ('cash_cny','accrued_cny')],'per-seat amount differs')
    put(AUDIT/'statsB.json',out);signal('stats B complete',n,len(rep))
if __name__=='__main__':run()
