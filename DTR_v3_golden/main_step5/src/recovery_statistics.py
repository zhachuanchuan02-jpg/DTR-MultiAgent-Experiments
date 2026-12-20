"""Re-evaluate the actually reconstructible cohorts, keeping outcomes under the original blind.
A uses per-block events and the old signed exports. B uses round barriers, fresh certificates and
integer reallocation of the *same old windows*. Neither can be a complete HTTP ledger audit.
No new outcomes are assigned to partial repeat blocks. No prices are imputed to later seats.
"""
from recovery_finance import *
import numpy as np,stats_a as a,stats_b as b,dual,shutil
def cohorts():
    sel=selection();complete=[p for p in sel['repeated'] if all((DATA/'blocks'/p/(arm+'.json')).is_file() for arm in sel['allocation'][p]['repeat'])]
    prior=[x['p'] for x in csvrows(OLD/'matrix.csv') if x['group']=='second']
    require(len(prior)==13 and len(complete)==15 and set(prior)<set(complete) and set(sel['repeated'])-set(complete)=={'M147','M217','M293'},'cohort drift')
    return sel,prior,complete
def subset(sel,repeats):
    return dict(sel,repeated=repeats)
def sequence(s):
    for p in read(DATA/'plan.json')['body']['priority']:yield p,'prefix'
    for where,group in [('selected','main'),('repeated','repeat')]:
        for p in s[where]:
            for arm in s['allocation'][p][group]:yield p,arm
def wins(use_fresh):
    if use_fresh:
        z=read(OUT/'PositiveAuditPartial.json')
        require(z['claims']==z['accepted']==z['kernel_equivalent']==11679,'fresh check not completed')
        keys={j['tag'] for j in rows(DR/'certified.jsonl')}
        require(keys=={x['case']['tag'] for x in rows(DR/'clean_jobs.jsonl')},'fresh and committed tag set')
    else:keys={x['case']['tag'] for x in rows(DR/'clean_jobs.jsonl')}
    return {t for t in keys if t.endswith('.full')}
def raw_snapshot(s,items,price,win):
    # No fabricated replies. In the absence of raw text, count only existing tactic and error tags.
    keys=set(sequence(s));start={}
    for r in csvrows(ANA/'calls.csv'):
        key=(r['p'],r['arm'],int(r['r']))
        start[key]=min(start.get(key,r['start']),r['start'])
    costs={k:np.zeros((3,len(b.NAMES)),dtype=np.int64) for k in keys}
    z={k:np.zeros((3,4),dtype=np.int64) for k in keys}
    for x in items:
        p,arm=x['p'],x['arm']
        if (p,arm) not in keys:continue
        r,i=int(x['r']),int(x['seat']);step=r-(1 if arm=='prefix' else 3)
        ins,hit,out,reason=[int(x[k]) for k in ('prompt_tokens','cached','completion_tokens','reasoning_tokens')]
        values=[ins,ins-hit,hit,out,reason,ins+out,out-reason,out+reason,int(x['cl100k_input']),int(x['cl100k_output']),*price[int(x['id'])],0,1]
        costs[p,arm][step]+=values
        z[p,arm][step,i-1]=int(f'{p}.{arm}.{r}{i}.full' in win)
    sums=defaultdict(Counter);prior={};base={}
    for p,arm in sequence(s):
        errors=[];families=[];seen=set()
        for j,r in enumerate([1,2] if arm=='prefix' else [3,4,5]):
            d=read(folder(p,arm)/f'{r}.json')['body'];tt=d['times'];ev=d['events']
            require(costs[p,arm][j,-1]==4,'incomplete old window coverage')
            elapsed=dt(tt['verified'])-min(dt(start[p,arm,r]),dt(tt['begin']))
            costs[p,arm][j,b.NAMES.index('ms')]=elapsed//datetime.timedelta(milliseconds=1)
            err=[t['error'] for t in ev];fam=[b.family(t['tactics']) for t in ev]
            errors.append(err);families.append(fam)
            require([int(t['verified']) for t in ev]==z[p,arm][j].tolist(),'certificate-event discrepancy')
            if arm=='prefix':continue
            cluster=Counter(t for t in err if t);tags=set(fam)-{0}
            sums[arm].update(families=len(tags),tactics=len({t for e in ev for t in e['tactics']}),tagged=4-fam.count(0),
                collapsed=int(len(tags)==1 and fam.count(0)<2),simultaneous=sum(n*(n-1)//2 for n in cluster.values()),
                errors=sum(cluster.values()),old_errors=sum(n for k,n in cluster.items() if k in prior[p]),
                earlier=sum(n for k,n in cluster.items() if k in seen),truncated=sum(t['finish']=='length' for t in ev),attempts=sum(t['attempted'] for t in ev))
            seen.update(cluster)
        if arm=='prefix':
            prior[p]={v for v,n in Counter(t for u in errors for t in u if t).items() if n>1};base[p]=families[-1];continue
        for j in range(4):
            h='reset' if j+1 in s['allocation'][p]['mask_order'][:int(arm[-1])] else 'keep'
            f,g=base[p][j],families[0][j]
            sums[arm][h+'_n']+=1;sums[arm][h+'_success']+=int(z[p,arm][:,j].any())
            sums[arm][h+'_same']+=int(bool(f) and f==g);sums[arm][h+'_comparable']+=int(f!=0 and g!=0)
            sums[arm]['repeat_error']+=sum(bool(u[j]) and u[j]==v[j] for u,v in zip(errors,errors[1:]))
    labels=set().union(*(x.keys() for x in sums.values()))
    st={phase(k)+'/'+core(k):{v:row[v] for v in labels} for k,row in sums.items()}
    return costs,z,st,price
def compare_exact(x,y):
    n,errors=dual.compare(x,y)
    if errors:print('Differing fields, values withheld:',[r[0] for r in errors[:5]])
    require(not errors,'disagreement');return sum(n.values())
def rebuild(use_fresh):
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'temporary review only')
    sel,prev,reps=cohorts()
    s=subset(sel,prev);items,price,_=receipts()
    h=index();w=wins(use_fresh);dest=OUT/'reproduced_22214'
    tmp=dest/'analysis';tmp.mkdir(parents=True,exist_ok=True)
    for nm in ['calls.csv','chronology.csv']:
        if not (tmp/nm).exists():shutil.copyfile(OLD/nm,tmp/nm)
        require(fhash(tmp/nm)==h['checkpoint_22214/analysis/'+nm],'drift')
    # Supply only the known, eligible block total expected by path A. Not a replacement bill.
    target=set(sequence(s))
    amt=sum(int(t['total_tokens']) for t in items if (t['p'],t['arm']) in target)
    require(amt==read(OLD/'BillingAudit.json')['A']['counts']['token_totals'][-1],'scope total')
    shutil.copyfile(OLD/'BillingAudit.json',tmp/'BillingAudit.json')
    for mod in (a,b):
        mod.selection=lambda:s;mod.all_experiments=lambda:sequence(s)
        mod.ANA=tmp;mod.AUDIT=dest
    b.raw=lambda:raw_snapshot(s,items,price,w)
    a.run();b.run()
    previous=read(ANA/'DualStatistics.json')
    require(fhash(ANA/'DualStatistics.json')==h['analysis/DualStatistics.json'] and previous['status']=='INTERIM','old statistics')
    left=read(dest/'statsA.json');right=read(dest/'statsB.json')
    n=compare_exact(left,right);check=compare_exact(previous['main'],left)
    require(n==check and left['repeat_n']==13 and left['n']==150,'scope')
    scope=dict(primary=150,complete_repeats_with_resource_data=13,complete_repeats_for_outcomes=len(reps),
            supported_calls=22120,resource_token_total=amt,scalar_comparisons=n,disagreements=0,
            archival_equalities=check,original_http_available=False,includes_missing_arms=False,
            caveat='Shared historical exported token fields and cost boundaries. Strategy recounted from stored tags, not rerun on absent raw transcripts.',
            fresh_certificates=use_fresh,status='PARTIAL',gate=False,
            statistics_sha256=[fhash(dest/('stats'+i+'.json')) for i in 'AB'])
    if use_fresh:put(OUT/'RecoveredStatistics.json',scope)
    print('Comparisons',n,'original matching fields',check,'paid units covered',amt,'fresh',use_fresh)
if __name__=='__main__':rebuild('--preview' not in sys.argv)
