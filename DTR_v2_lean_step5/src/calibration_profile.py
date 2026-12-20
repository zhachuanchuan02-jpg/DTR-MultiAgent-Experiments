"""Additional gate-only diagnostics from saved records. No inference.
The manual grouping is a sensitivity analysis; 'same claim' here does not
assert that Lean checked an equivalence theorem between two propositions.
"""
from evidence import getruns,read,ROOT,require,write_table,put,norm_prop,readable,parse,Counter,defaultdict,count
from group_facts import read_csv
from design_math import wilson
from statistics import median,mean
from itertools import combinations
def prefix_groups():
    facts=read_csv('facts.csv')
    review=read(ROOT/'analysis/reviewed_facts.json')
    norm_by_alias={(x['id'],x['alias']):x['norm'] for x in facts if x['arm']=='prefix'}
    grp={(r['id'],norm_by_alias[r['id'],k]):r['label'] for r in review for k in r['aliases'].split() if r['eligible']=='1'}
    records=defaultdict(list)
    for row in facts:
        if row['arm']=='prefix':records[row['id']].append(row)
    return grp,records
def analyze():
    qs,runs=getruns();qmap={q['id']:q for q in qs};group,records=prefix_groups()
    errs=read(ROOT/'analysis/mechanisms.json')
    diag={(r['id'],r['arm']):r for r in errs}
    selected=read(ROOT/'data/inspection.json')
    inv=read(ROOT/'analysis/invariants.json')
    metric=read(ROOT/'analysis/metrics.json')
    keys={(r['id'],r['arm']):r for r in metric}
    deps=read_csv('proof_dependencies.csv')
    factrows={(r['id'],r['arm'],r['alias']):r for r in read_csv('facts.csv')}
    out={};summary=[];links=[]
    for q,paths in runs.items():
        prefix=paths['prefix']
        all_norm={x['norm'] for x in records[q]}
        public_norm={x['norm'] for x in records[q] if x['public']=='1'}
        eligible={group[q,n] for n in all_norm if (q,n) in group}
        public={group[q,n] for n in public_norm if (q,n) in group}
        private=eligible-public
        snap=read(ROOT/'data/snapshots'/(q+'.json'))['body']
        live_pub={k for c in snap['c0'] for k in c['facts']}
        require(set(live_pub)=={x['alias'] for x in records[q] if x['public']=='1'},'different public set')
        capacity=[dict(note=count(s['note']),attempt=count(s['last']),diagnostic=count(s['diag']),facts=len(s['own'])) for s in snap['priv']]
        for arm,run in paths.items():
            m=keys[q,arm];d=diag[q,arm];es=run['events']
            involved=[e for e in deps if e['id']==q and e['arm']==arm and e['prior']=='1']
            reachable=set();old=set();productive=set();fin=set();prior_only=set()
            if arm!='prefix':
                for e in es[:4]:
                    for k in e['visible_in']:
                        n=factrows[q,'prefix',k]['norm']
                        if (q,n) in group:reachable.add(group[q,n])
                require(public<=reachable<=eligible,'invalid availability')
                for r in involved:
                    if r['inherited']!='1':continue
                    n=r['from_goal'];label=group.get((q,n))
                    if label is None:continue
                    old.add(label)
                    if r['kind']=='full':
                        fin.add(label);productive.add(label)
                    else:
                        dest=factrows[q,arm,'L'+r['r']+r['seat']]['norm']
                        if dest not in all_norm:productive.add(label)
                    if label in private:prior_only.add(label)
                require(old<=reachable,'used group outside initial visibility')
                links.append(dict(id=q,arm=arm,all_groups=len(eligible),private_only=len(private),
                                    reachable=len(reachable),used=len(old),used_private_only=len(prior_only),
                                    used_for_other_surface_or_solution=len(productive),used_in_solution=len(fin)))
            summary.append(dict(id=q,band=qmap[q]['stratum'],arm=arm,Y=m['solved'],wins=m['wins'],length=m['truncated'],
                empty_action=sum(not e['has_action'] for e in es),missing_proof=12-m['attempts'],
                no_content=sum(not readable(run,e)['content'].strip() for e in es),facts=m['facts'],private=m['private'],
                public=m['public'],distinct=d['distinct_facts'],old_distinct=len(all_norm),old_public_distinct=len(public_norm),
                old_groups=len(eligible),old_private_exclusive=len(private),direct_self=m['own_deps'],direct_peer=m['peer_deps'],
                mentioned=d['peer_mentions'],same=d['strict_same'],errors=d['strict_failures'],repeat=d['strict_repeats'],
                old_patterns=d['old_signatures'],pattern_hits=d['old_recur'],old_occurrences=d['old_exposure']))
        out[q]=dict(id=q,groups=sorted(eligible),exclusive=sorted(private),prefix_private_sizes=capacity,
                    prefix_eligible=not prefix['solved'],n_peer_codes=sum(e['peer']=='1' and e['id']==q and e['arm']=='prefix' and e['prior']=='1' for e in deps))
    rollups={}
    for label,s in [('all',[r for r in summary if r['arm']=='prefix']),
                    ('solved',[r for r in summary if r['arm']=='prefix' and r['Y']]),
                    ('stalled',[r for r in summary if r['arm']=='prefix' and not r['Y']]),
                    ('suffix',[r for r in summary if r['arm']!='prefix'])]:
        rollups[label]={k:sum(r[k] for r in s) for k,v in summary[0].items() if type(v)==int}
        rollups[label]['runs']=len(s)
        rollups[label]['ever_private']=sum(bool(x['private']) for x in s)
        rollups[label]['any_unique_private_group']=sum(bool(x['old_private_exclusive']) for x in s)
        rollups[label]['old_pattern_runs']=sum(bool(x['old_patterns']) for x in s)
    write_table('path_diagnostics.csv',summary)
    if links:write_table('group_reuse.csv',links)
    pinfo=dict(by_q=out,summary=rollups)
    put(ROOT/'analysis/calibration_profile.json',pinfo)
    print('runs; truncated; private; exclusive groups; strict repeats/valid errors; same pairs')
    for k,x in rollups.items():
        print(k,*(x[l] for l in ('runs','length','private','old_private_exclusive','repeat','errors','same')))
    return pinfo
if __name__=='__main__':analyze()
