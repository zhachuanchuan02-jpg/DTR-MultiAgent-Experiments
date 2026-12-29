"""Aggregate Gate 1 descriptive checks only. No provider or generation access."""
from evidence import *
from group_facts import read_csv
from design_math import budget,forecast,wilson
import numpy as np
def pool_stats(rows,mech,calls):
    n=len(rows)
    require(n>0 and len(calls)==n*12,'call count')
    keys=['solved','wins','attempts','facts','private','public','public_refs','peer_deps','own_deps','truncated','n_error','n_repeats','cross_round_repeats','same','pairs','paired_errors','distinct','collapse','cards']
    agg={k:sum(r[k] for r in rows) for k in keys}
    agg.update({k:sum(r[k] for r in mech) for k in ['distinct_facts','peer_tips','peer_visible_attempts','peer_mentions','prior_edges','cross_proof_edges','strict_failures','strict_repeats','repeated_in_later_round','strict_same','strict_eligible_pairs','nonparse_same','old_signatures','old_recur','old_exposure','used','full_used','used_private','used_public']})
    agg.update(n=n,requests=len(calls),max_card=max(r['max_card'] for r in rows),kinds=dict(sum((Counter(r['kinds']) for r in mech),Counter())),solved_interval=wilson(agg['solved'],n) if len({r['id'] for r in rows})==n else None)
    agg.update({k:sum(int(r[k]) for r in calls) for k in ['input','cache','output','reasoning','tokens']})
    agg.update(cny=sum(float(r['cny']) for r in calls),lat_s={p:float(np.quantile([float(r['latency_s']) for r in calls],v)) for p,v in [('median',.5),('p90',.9),('max',1.)]})
    agg.update(avg_latency=float(np.mean([float(r['latency_s']) for r in calls])),old_families=sum(r['old_signatures']>0 for r in mech),
               verified_private_families=sum(r['private']>0 for r in rows),first_resolutions=dict(Counter(str(r['first']) for r in rows)))
    return agg
def gates(interim=False):
    qs,runs=getruns();metrics=read(ROOT/'analysis/metrics.json');mechanisms=read(ROOT/'analysis/mechanisms.json');calls=read_csv('calls.csv')
    records=[{**i,'n':int(i['n']),'amount_cny':float(i['amount_cny'])}for i in read_csv('cost_by_arm.csv')]
    ledger=read(ROOT/'analysis/account.json')
    ids=[q['id'] for q in qs]
    p=[r for r in metrics if r['arm']=='prefix'];validate=len(p)==len(qs)
    require(validate,'unfinished pilot')
    chosen=read(ROOT/'data/inspection.json')
    picks=[x for x in chosen if len(runs[x])==8]
    require(interim or len(picks)==len(chosen),'missing inspection arm')
    labels={'prefix':lambda r:r['arm']=='prefix','v2_prompt':lambda r:r['arm']=='prefix' and r.get('id',r.get('q'))!='M007',
            'base14':lambda r:r['arm']=='prefix' and r.get('id',r.get('q')) in ids[:14],
            'suffix':lambda r:r['arm']!='prefix','on':lambda r:r['arm'].startswith('on'),
            'off':lambda r:r['arm'].startswith('off'),'placebo':lambda r:r['arm']=='placebo'}
    standard=[r for r in calls if not r['arm'].startswith('cap_')]
    out={}
    for label,cond in labels.items():
        out[label]=pool_stats(list(filter(cond,metrics)),list(filter(cond,mechanisms)),list(filter(cond,standard)))
    out['inspection']=picks
    out['bands']=forecast(qs[:14],p,read(ROOT/'data/held_out.json'))
    out['budget']=budget(ledger,[r for r in records if not r['arm'].startswith('cap_')])
    diags=read(ROOT/'analysis/invariants.json')
    comp=defaultdict(Counter)
    for x in diags:
        for key,stats in x['comparisons'].items():
            comp[key].update(stats);comp[key]['dis']=comp[key]['dis']+(stats['ya']!=stats['yb'])
    out['comparisons']={a:dict(v) for a,v in comp.items()}
    matched=defaultdict(Counter)
    for iid in picks:
        d=runs[iid];reset=set(d['on2']['reset'])
        for a in ('on','off'):
            for arm,end in [(a+'2',a+'0'),(a+'4',a+'0')]:
                for i,(x,y) in enumerate(zip(d[arm]['events'][:4],d[end]['events'][:4]),1):
                    tag='all' if arm.endswith('4') else 'changed' if i in reset else 'unchanged'
                    matched[tag].update(samples=1,same=int(x['action']==y['action']),both_sent=int(x['has_action'] and y['has_action']),
                                        same_when_sent=int(x['has_action'] and y['has_action'] and x['action']==y['action']))
    out['dose_first']=dict(matched)
    out['same_input']={}
    for name in ['placebo','off_splice','same_exposure_0','same_exposure_2','same_exposure_4']:
        out['same_input'][name]=dict(agreed=comp[name]['act4'],n=len(picks)*4,raw=comp[name]['text4'])
    declared=read_csv('proof_dependencies.csv')
    cards={(r['id'],r['arm'],r['r'],r['seat']):r['norm'] for r in read_csv('facts.csv')}
    cpy=[e for e in declared if e['peer']=='1' and e['kind']=='lemma' and e['from_goal']==cards[e['id'],e['arm'],e['r'],e['seat']]]
    out['peer_edges']=dict(total=sum(e['peer']=='1' for e in declared),lexical_restatements=len(cpy),full=sum(e['peer']=='1' and e['kind']=='full' for e in declared))
    out['peer_details']=[r for r in declared if r['peer']=='1']
    out['paths']={a:{i:runs[i][a]['solved'] for i in picks} for a in ('on0','on2','on4','off0','off2','off4','placebo')}
    if not interim:put(ROOT/'analysis/dashboard.json',out)
    print({k:(v['solved'],v['n']) for k,v in out.items() if k in labels})
    print('candidate budget',out['budget']['affordable'],'confirmed peer terms',out['peer_edges'])
    return out
if __name__=='__main__':
    import sys
    gates('--interim' in sys.argv)
