"""Scoring path A. Online event records and exact proof-term edges."""
from design import *
from tables import write_csv
from itertools import combinations
from collections import Counter
from rawcodec import event
def route(tokens):
    categories={'algebra':'ring ring_nf linear_combination field_simp polyrith','arithmetic':'nlinarith linarith omega norm_num interval_cases decide positivity','structure':'rcases cases induction by_cases constructor obtain ext','rewriting':'simp simp_all simpa rw rwa unfold change subst','apply':'exact apply refine exact_mod_cast','search':'grind aesop tauto'}
    for t in tokens:
        for key,values in categories.items():
            if t in values.split():return key
    return 'other' if tokens else ''
def records(armrun,pref):
    es=armrun['events'];id=armrun['id'];a=armrun['arm'];lags=pref['events']
    period=0 if a=='prefix'else 3
    old={s for s,n in Counter(e['error']for e in lags if e['error']).items()if n>=2}
    errors=Counter(e['error']for e in es if e['error']);overlap=old&set(errors)
    z=[];seatdata=[];reply={}
    for e in es:
        i=e['seat'];r=e['round'];reply[r,i]=read(STEP/id/a/f'{r-period}.{i}.json')
    for i in range(1,5):
        group=[e for e in es if e['seat']==i];before=[e for e in lags if e['seat']==i]
        err=[e['error']for e in group if e['error']]
        pr=[route(e['tactics'])for e in before];cur=[route(e['tactics'])for e in group]
        peers={e['error']for e in es if e['seat']!=i and e['error']}
        z.append(int(any(e['verified']for e in group)))
        seatdata.append(dict(seat=i,role=group[0]['role'],reset=int(i in armrun['reset']),y=z[-1],
            wins=sum(e['verified']for e in group),errors=len(err),recurrence=len(err)-len(set(err)),old_hits=sum(s in old for s in err),
            peer_errors=sum(s in peers for s in err),truncated=sum(e['finish']=='length'for e in group),
            attempts=sum(e['attempted']for e in group),facts=sum(bool((e['lemma']or{}).get('ok'))for e in group),
            private=sum(bool((e['lemma']or{}).get('ok')and not e['shared'])for e in group),r3fact=int(bool((group[2]['lemma']or{}).get('ok'))),
            last_chars=len(reply[period+3,i]['content']),reply_chars=sum(len(reply[period+r,i]['content'])for r in (1,2,3)),
            stale=int(bool(group[-1]['error'] and group[-1]['error']==group[-2]['error'])),
            same_action=int(group[-1]['has_action']and group[-2]['action']==group[-1]['action']),
            route_cont=int(bool(pr[-1]and cur[0]==pr[-1])),route_comparable=int(bool(pr[-1]and cur[0])),
            out_routes=len(set(cur)-{''}),last_route=cur[-1],first_route=cur[0]))
    pair_err=same=div=collapse=0;across=0;history=set()
    for t in (0,4,8):
        block=es[t:t+4]
        for x,y in combinations(block,2):
            if x['error'] and y['error']:
                pair_err+=1;same+=int(x['error']==y['error'])
        routes=[route(e['tactics'])for e in block if e['tactics']]
        div+=len(set(routes));collapse+=int(len(routes)>=3 and len(set(routes))==1)
        across+=sum(e['error']in history for e in block if e['error'])
        history.update(e['error']for e in block if e['error'])
    links={};adopt=Counter()
    for e in es:
        for k in ('full','lemma'):
            v=e[k]
            if not v or not v['ok']:continue
            item=event(id,a,e['round'],e['seat'],k);deps=sorted(v['semantic'])
            links[item]=deps
            for lemma in deps:
                if int(lemma[1])>=e['round']:continue
                assert lemma in e['visible_in']
                if int(lemma[2])==e['seat']:adopt['own']+=1
                else:
                    adopt['peer']+=1
                    adopt['peer_old'if int(lemma[1])<=3 else 'peer_new']+=1
                    if k=='full':adopt['peer_full']+=1
    wins=[e for e in es if e['verified']]
    row=dict(q=id,arm=a,solved=int(armrun['solved']),mask=armrun['reset'],z=z,
        wins=len(wins),first=min((e['round']for e in wins),default=0),
        facts=sum(s['facts']for s in seatdata),shared=sum(e['shared']for e in es),private=sum(s['private']for s in seatdata),
        attempts=sum(e['attempted']for e in es),complete=sum(e['attempted']and e['finish']!='length'for e in es),
        cut=sum(e['finish']=='length'for e in es),duplicates=sum(e['markers'].count('PROOF')>1 for e in es),
        safety=sum(e['full'].get('error','').startswith('safety:')for e in es),
        errors=sum(errors.values()),repeated=sum(errors.values())-len(errors),cross_round=across,e0=len(old),e0hit=len(overlap),
        err_hits=sum(errors[k]for k in old),pairs=18,paired_errors=pair_err,same=same,diversity_sum=div,collapse=collapse,
        tactics=len({t for e in es for t in e['tactics']}),own=adopt['own'],peer=adopt['peer'],peer_old=adopt['peer_old'],peer_new=adopt['peer_new'],peer_full=adopt['peer_full'])
    assert max(z)==row['solved']and row['facts']==row['shared']+row['private']
    return row,seatdata,links
def score(cases):
    result=[];S=[];graph={};pre={}
    for id,a in cases:
        r=read(LOG/'runs'/id/(a+'.json'))
        if a=='prefix':pre[id]=r
        x,s,g=records(r,pre[id]);result.append(x)
        S.extend([dict(q=id,arm=a,**data)for data in s]);graph.update(g)
    return dict(runs=result,seats=S,links=graph)
def main():
    from boundary_audit import schedule
    seq=schedule(len(read(D/'selected.json')))
    result=score(seq);put(A/'event_score.json',result)
    write_csv(A/'runs.csv',result['runs']);write_csv(A/'seats.csv',result['seats'])
    print('Scoring A',len(result['runs']),'runs',len(result['seats']),'seat trajectories',len(result['links']),'acceptances')
if __name__=='__main__':main()
