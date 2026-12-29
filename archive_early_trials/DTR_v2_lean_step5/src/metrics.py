"""Descriptive Gate 1 measures, all co-occurrence measures are proxies."""
from common import *
from collections import Counter,defaultdict
from itertools import combinations
from statistics import mean,median
from team import mask2,seats,load_frozen,parse,tactics,card_text,count
from budget import STEP
from pilot import selected
def avg(xs):
    xs=list(xs)
    return sum(xs)/len(xs) if xs else None
def ratio(x,y):return x/y if y else None
def old_errors(run):
    return {s for s,n in Counter(e['error'] for e in run['events'] if e['error']).items() if n>=2}
def e_byround(run):return [run['events'][i:i+4] for i in (0,4,8)]
def flag(e):return e['verified']
def facts(e):return bool((e.get('lemma') or {}).get('ok'))
def readable(run,e):
    n=e['round'] if run['arm']=='prefix' else e['round']-3
    return read(STEP/run['id']/run['arm']/(str(n)+'.'+str(e['seat'])+'.json'))
def classify(tactics):
    if not tactics:return ''
    groups={'algebra':'ring ring_nf linear_combination field_simp polyrith','arithmetic':'nlinarith linarith omega norm_num interval_cases decide positivity','structure':'rcases cases induction by_cases constructor obtain ext','rewriting':'simp simp_all simpa rw rwa unfold change subst','apply':'exact apply refine exact_mod_cast','search':'grind aesop tauto'}
    for t in tactics:
        for k,v in groups.items():
            if t in v.split():return k
    return 'other'
def summarize(run,prefix=None):
    es=run['events'];E0=old_errors(prefix or run)
    repeated=sum(n-1 for n in Counter(e['error'] for e in es if e['error']).values())
    same=0;pair_n=0;present=0;distinct=[];collapsed=0;recur=0;history=set()
    for block in e_byround(run):
        for a,b in combinations(block,2):
            pair_n+=1
            present+=int(bool(a['error'] and b['error']))
            same+=int(bool(a['error'] and a['error']==b['error']))
        recur+=sum(e['error'] in history for e in block if e['error'])
        history.update(e['error'] for e in block if e['error'])
        routes=[classify(e['tactics']) for e in block if e['tactics']]
        distinct.append(len(set(routes)))
        collapsed+=int(len(routes)>=3 and len(set(routes))==1)
    incoming=[];usage=[];references=[];selfdeclared=0
    for e in es:
        d=readable(run,e)
        valid_ids=set(e['public_in'])
        p=parse(d['content'])
        mentioned={k for k in re.findall(r'\bL[1-6][1-4]\b',p['proof']+' '+p['justify']) if k in valid_ids and int(k[-1])!=e['seat']}
        references.extend(sorted(mentioned))
        selfdeclared+=int(e['round']>1 and any(int(k)!=e['seat'] for k in re.findall(r'\bfrom seat\s*([1-4])\b',p['tip'],re.I)))
        for typ in ['lemma','full']:
            res=e[typ]
            if res and res['ok']:
                for lemma in res.get('semantic',res['direct']):
                    if not re.fullmatch('L[1-6][1-4]',lemma): continue
                    if int(lemma[1])<e['round']:
                        require(lemma in e['visible_in'],'invisible use')
                        usage.append(lemma)
                        if int(lemma[-1])!=e['seat']:
                            require(lemma in valid_ids,'invalid public dependency')
                            incoming.append(lemma)
    counts=Counter(e['error'] for e in es if e['error'])
    public_n=sum(e['shared'] for e in es)
    private_n=sum(facts(e) and not e['shared'] for e in es)
    hit=[e for e in es if e['verified']]
    return dict(id=run['id'],arm=run['arm'],solved=int(run['solved']),wins=len(hit),first=min((e['round'] for e in hit),default=None),
        attempts=sum(e['attempted'] for e in es),truncated=sum(e['finish']=='length' for e in es),
        facts=private_n+public_n,private=private_n,public=public_n,public_refs=len(references),peer_deps=len(incoming),self_cites=selfdeclared,
        own_deps=len(usage)-len(incoming),n_error=sum(counts.values()),n_repeats=repeated,cross_round_repeats=recur,
        e0=len(E0),e0hit=len(E0&set(counts)),err_attempts=sum(e['error'] in E0 for e in es),same=same,pairs=pair_n,
        paired_errors=present,distinct=sum(distinct),collapse=collapsed,
        tactics=len({t for e in es for t in e['tactics']}),cards=sum(e['card_n'] for e in es),max_card=max(e['card_n'] for e in es))
def seat_success(es):return [int(any(e['verified'] and e['seat']==i for e in es)) for i in range(1,5)]
def compare(a,b):
    require(len(a)==len(b)==12,'size')
    return dict(input4=sum(x['req_sha']==y['req_sha'] for x,y in zip(a[:4],b[:4])),
        input=sum(x['req_sha']==y['req_sha'] for x,y in zip(a,b)),
        text4=sum(x['reply_sha']==y['reply_sha'] for x,y in zip(a[:4],b[:4])),
        act4=sum(x['action']==y['action'] for x,y in zip(a[:4],b[:4])),
        active4=sum(x['has_action'] and y['has_action'] for x,y in zip(a[:4],b[:4])),
        both_empty4=sum(not(x['has_action'] or y['has_action']) for x,y in zip(a[:4],b[:4])),
        act=sum(x['action']==y['action'] for x,y in zip(a,b)),
        traj=sum(all(a[t+i]['action']==b[t+i]['action'] for t in (0,4,8)) for i in range(4)),
        same_success=sum(x['verified']==y['verified'] for x,y in zip(a,b)),
        same_z=sum(x==y for x,y in zip(seat_success(a),seat_success(b))),ya=max(seat_success(a)),yb=max(seat_success(b)))
def diagnostics(q,runs):
    reset=seats(q,'on2');d={k:v['events'] for k,v in runs.items() if k!='prefix'}
    offsplice=[(d['off4'] if j%4+1 in reset else d['off0'])[j] for j in range(12)]
    controls={'placebo':compare(d['on0'],d['placebo']),'off_splice':compare(offsplice,d['off2']),'reset_all':compare(d['on0'],d['on4'])}
    for k in (0,2,4):controls['same_exposure_'+str(k)]=compare(d['on'+str(k)],d['off'+str(k)])
    for arm in ('on','off'):
        controls[arm+'_reset_two']=compare(d[arm+'0'],d[arm+'2'])
        controls[arm+'_reset_all']=compare(d[arm+'0'],d[arm+'4'])
    for lab,v in controls.items():
        expect=2 if lab.endswith('reset_two') else 0 if lab.endswith('reset_all') else 4
        require(v['input4']==expect,'first-round treatment mismatch '+lab)
    require(set(r['origin'] for r in runs.values())=={load_frozen(q)['sha']},'unmatched origin')
    return dict(id=q['id'],reset=sorted(reset),comparisons=controls,seat_success={k:seat_success(v) for k,v in d.items()},synthetic=seat_success(offsplice))
def getruns():
    qs,plan=selected();allruns={}
    for q in qs:
        d={}
        for arm in ['prefix']+plan['arms']:
            p=ROOT/'logs/runs'/q['id']/(arm+'.json')
            if p.exists():d[arm]=read(p)
        if d:allruns[q['id']]=d
    return qs,allruns
def results():
    qs,runs=getruns()
    stats=[summarize(r,d['prefix']) for d in runs.values() for r in d.values()]
    checks=[diagnostics(q,runs[q['id']]) for q in qs if len(runs.get(q['id'],{}))==8]
    return stats,checks
if __name__=='__main__':
    s,c=results()
    put(ROOT/'analysis/metrics.json',s);put(ROOT/'analysis/invariants.json',c)
    print(len(s),'arms',len(c),'complete blocks')
    for x in s[-5:]:print(x['id'],x['arm'],{k:x[k] for k in ['solved','wins','facts','private','public_refs','peer_deps','truncated','n_repeats','same']})
