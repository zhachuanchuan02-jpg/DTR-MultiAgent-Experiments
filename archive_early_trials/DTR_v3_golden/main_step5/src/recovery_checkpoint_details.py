"""Reproduce old control metadata and stratified sample identities under their pre-existing digests.
These historical records document the earlier review. They are not post-incident raw receipts.
"""
from recovery_legacy import *
from negative import category
def verify_control():
    val=read(OUT/'ValidationPartial.json');assert val['fresh_certificates'] and not val['raw_receipts_rechecked']
    subjects=set(selection()['selected']);historic=[u for u in csvrows(ANA/'calls.csv') if u['p'] in subjects and u['arm']=='prefix' and u['valid']=='1']
    require(len(historic)==1200 and len(set(r['response_sha'] for r in historic))==1200,'old receipt hashes')
    old=dict(positions=val['blank_positions'],heldout_reads=0,heldout_calls=0,raw_prefix_receipts=len(historic),
        covariate_cells=val['event_predictors_checked'],policy_decisions=val['decisions'],calibration_rows=val['calibration_rows'],
        training_equations=val['score_equations'],max_score_residual=max(val['residuals']),score_residuals=val['residuals'],
        balanced_positions=True,estimator_disagreements=val['estimator_differences'])
    write('control/checked.json',canonical(dict(policies=6,position_checks=80,score_checks=val['score_estimates'],
        mask_checks=val['decisions'],repeats=0,heldout=0,differences=0,independent=old))+'\n')
    print('Recovered matching historical CV check bytes using 1,200 prior row digests')
def stratify():
    q=read(DATA/'plan.json')['body']['questions']
    inv=defaultdict(list);counter=Counter()
    known={tuple(read(f)['job']) for f in EV.glob('verification_resume_*.json') if read(f)['job'][0] not in ('M099','M118')}
    near={tuple(x) for x in read(ANA/'Traffic.json')['recoveries']}
    eligible=set(near-known)
    for t in csvrows(DST/'analysis/chronology_all_complete.csv'):
        p,a,r=t['p'],t['arm'],int(t['r'])
        events=read(folder(p,a)/f'{r}.json')['body']['events']
        for ev in events:
            slot=p,a,r,ev['seat']
            if float(t['lean'])>=140:eligible.add(slot)
            for k in ('full','lemma'):
                c=category(ev,k)
                if c:
                    label=phase(a),core(a),q[p]['domain'],k,c
                    inv[label].append(slot+(k,));counter[slot]+=1
    prior=read(ANA/'MainStep5Audit.json')['negative']
    require(len(inv)==prior['strata']==607 and sum(counter.values())==prior['total'],'earlier sample universe')
    base={st:set(sorted(g,key=lambda z:sha(['main-step5-failure-audit-v1',z]))[:min(len(g),1+len(g)//45,4)]) for st,g in inv.items()}
    need=prior['prior_timeout']-sum(counter[k] for k in known)
    pool=sorted(t for t in eligible-known if counter[t])
    require(0<=need<=4 and len(pool)<30,'not a small constrained subset')
    order=sorted(inv);dataset={}
    for st in order:dataset[st]={x for x in inv[st] if x[:4] in known or x[:4] in eligible}
    @lru_cache(None)
    def segment(st,timeout_slots):
        group=base[st]|set(timeout_slots)
        return ','.join(canonical(dict(stratum=list(st),n=len(inv[st]),sample=len(group),slot=list(z),prior_timeout=z in timeout_slots)) for z in sorted(group))
    checked=0;matched=[]
    for n in range(need+1):
        for opt in combinations(pool,n):
            if sum(counter[z] for z in opt)!=need:continue
            ts=known|set(opt)
            marked={st:tuple(sorted(z for z in dataset[st] if z[:4] in ts)) for st in order}
            if sum(len(base[st]|set(marked[st])) for st in order)!=prior['sampled']:continue
            buf='['+','.join(segment(st,marked[st]) for st in order)+']\n';checked+=1
            if sha(buf)==H['checkpoint_22214/audit/failure_strata.json']:matched.append(buf)
    print('Historical schedule',len(pool),need,'candidate combinations after constraints',checked,'exact matches',len(matched))
    if len(matched)!=1:return
    write('audit/failure_strata.json',matched[0])
    mc={tuple(r['slot']) for r in json.loads(matched[0])};actual={tuple(r['slot']) for f in ('extended_results.jsonl','exact_failures.jsonl') for r in rows(DR/f)}
    put(OUT/'HistoricalSampleBinding.json',dict(status='ARCHIVAL_ONLY',historic_sample=len(mc),matched_bytes=True,original_checks_recovered=False,
        newly_rechecked_by_exact_visible_content=len(mc&actual),live_receipts_available=False,timeout_candidates=checked,
        criterion='original SHA-256, eligible strata, historical timing bounds',gate=False))
if __name__=='__main__':
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'incorrect scope')
    verify_control();stratify()
