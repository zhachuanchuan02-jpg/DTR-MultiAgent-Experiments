"""Gate 1.5 diagnostics for observed trajectories. No inferred mixed arms."""
from common import *
from collections import Counter
from evidence import write_table
from statistics import mean,median
import csv,sys
A=ROOT/'analysis'
data=lambda n:read(A/(n+'.json'))
def tab(f):
    with (A/(f+'.csv')).open() as src:return list(csv.DictReader(src))
def compute():
    plan=read(ROOT/'data/gate15_plan.json')
    ids=read(ROOT/'data/inspection.json')
    cases=read(ROOT/'data/calibration.json')
    ref=data('second_counts')
    posts=plan['arms']; vs=ref['outcomes']
    m={(x['id'],x['arm']):x for x in data('metrics')}
    h={(x['id'],x['arm']):x for x in data('mechanisms')}
    cost={(x['q'],x['arm']):x for x in tab('cost_by_arm')}
    composition={x['id']:x['stratum'] for x in cases}
    trials=[];flow=[]
    for q in plan['order']:
        for arm in ['prefix']+(plan['order_by_id'][q] if q in ids else []):
            if (q,arm) not in m:continue
            s,t,x=m[q,arm],h[q,arm],vs[q][arm]; fees=cost[q,arm]
            d=read(ROOT/'logs/runs'/q/(arm+'.json')); e=d['events']
            safety=sum(x['full'].get('error','').startswith('safety:') for x in e)
            uncut=sum(i['finish']!='length' and i['attempted'] and not i['full'].get('error','').startswith('safety:') for i in e)
            require(d['solved']==bool(x['solved']) and sum(x['successful_seats'])<=s['wins'] and s['attempts']==x['body'],'independent outcome')
            trials.append(dict(q=q,domain=next(w['domain'] for w in cases if w['id']==q),level=composition[q],arm=arm,solved=x['solved'],
                vector=''.join(map(str,x['successful_seats'])),first=s['first'],reset=''.join(map(str,d['reset'])),full=x['full'],truncated=x['length'],
                body=x['body'],noncut_body=x['noncut_body'],entered=s['attempts']-safety,entered_no_cut=uncut,
                safety=safety,lemmas=x['lemma'],private=s['private'],public=s['public'],peer=s['peer_deps'],
                errors=t['strict_failures'],repeats=t['strict_repeats'],same=t['strict_same'],distinct=s['distinct'],
                tokens=int(fees['tokens']),CNY=float(fees['amount_cny']),basis=fees['basis'],mean_s=float(fees['avg_s'])))
    def score(rows):
        stat={k:sum(r[k] for r in rows) for k in 'solved full truncated body noncut_body entered entered_no_cut safety lemmas private public peer errors repeats same distinct tokens'.split()}
        n=len(rows)
        return dict(runs=n,calls=12*n,distinct_successful_questions=sorted({r['q'] for r in rows if r['solved']}),**stat,
            CNY=round(sum(r['CNY'] for r in rows),6),mean_latency=round(mean(r['mean_s'] for r in rows),3) if n else None)
    pre=score([r for r in trials if r['arm']=='prefix'])
    post=score([r for r in trials if r['arm']!='prefix'])
    require(pre['runs']==8 and post['runs']==6*len(ids),'completed arm count')
    per={arm:score([r for r in trials if r['arm']==arm]) for arm in posts}
    for q in ids:
        for g in ['on','off']:
            z0,z2,z4=[vs[q][g+k]['successful_seats'] for k in '024']
            mask=set(plan['reset_map'][q]);assert len(mask)==2
            y0,y2,y4=map(max,[z0,z2,z4]); combo=max(z4[j] if j+1 in mask else z0[j] for j in range(4))
            keep=sum(z2[i]-z0[i] for i in range(4) if i+1 not in mask)
            row=dict(q=q,g=g,Y0=y0,Y2=y2,Y4=y4,keep_n=2,keep_delta=keep,save=y2*(1-y0)*(1-y4),
                loss=(1-y2)*max(y0,y4),combination_ref=combo,composition0=combo-y0,composition4=combo-y4,net=y2-combo)
            require(y2-y0==row['composition0']+row['net'] and y2-y4==row['composition4']+row['net'] and y2-max(y0,y4)==row['save']-row['loss'],'algebra')
            flow.append(row)
    def aggregate(g):
        return {k:sum(r[k] for r in flow if r['g']==g) for k in list(flow[0])[2:]} if flow else {}
    paired={g:aggregate(g) for g in ['on','off']}
    vlr=data('vlr');s=data('semantic_groups'); n=len(ids)
    both=round(post['solved']/post['runs'],6) if n else None
    trunc=round(post['truncated']/post['calls'],6) if n else None
    gates=dict(enrollment=8-pre['solved']>=3,private=s['with_frozen']>=2,
               recovery=bool(n and 15*post['runs']<=100*post['solved']<=50*post['runs'] and len(post['distinct_successful_questions'])>=2),
               length=bool(n and 4*post['truncated']<post['calls']))
    write_table('trial_metrics.csv',trials)
    if flow:write_table('paired_outcomes.csv',flow)
    result=dict(prefix=pre,suffix=post,by_arm=per,paired=paired,gates=gates,
        private_snapshots=dict(primary_frozen=s['with_frozen'],strict_history=s['with_unique'],
                               history_pass=s['with_unique']>=2),
        selected_pre=score([r for r in trials if r['arm']=='prefix' and r['q'] in ids]),
        strata={k:score([r for r in trials if r['level']==k and r['arm']=='prefix']) for k in ['C','B+']},
        vlr={k:v['overall'] for k,v in vlr.items()},recovery=both,truncation=trunc,
        participants=ids,all_stalled=ref['unsolved'],passed_all=all(gates.values()),future_stages_authorized=False)
    require(pre['full']+post['full']+pre['lemmas']+post['lemmas']==ref['verified_claims'],'accepted count mismatch')
    put(A/'summary.json',result)
    print('gate metrics',gates,ref['unsolved'],both,trunc)
    return result
if __name__=='__main__':compute()
