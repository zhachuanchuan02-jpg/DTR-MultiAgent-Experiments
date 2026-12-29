"""Independent aggregation from the hash-pinned call export. Retain the pre-incident cost boundary."""
from recovery_legacy import *
import io
def csvtext(records):
    f=io.StringIO(newline='');w=csv.DictWriter(f,fieldnames=list(records[0]));w.writeheader();w.writerows(records)
    return f.getvalue()
def chronology():
    group=defaultdict(list)
    for row in csvrows(ANA/'calls.csv'):group[row['p'],row['arm'],int(row['r'])].append(row)
    records=[]
    for (p,arm,r),batch in sorted(group.items()):
        f=folder(p,arm)/f'{r}.json'
        if str(f.relative_to(ROOT)) not in H:continue
        tt=read(f)['body']['times']
        first=min(row['start'] for row in batch);last=max(row['end'] for row in batch)
        require(first<=last<=tt['received']<=tt['verified'],'chronology')
        records.append(dict(p=p,arm=arm,phase=phase(arm),r=r,attempts=len(batch),first=first,last=last,verified=tt['verified'],
            https=seconds(first,last),lean=seconds(tt['received'],tt['verified']),total=seconds(min(tt['begin'],first),tt['verified'])))
    require(len(records)==5552,'rounds')
    write('analysis/chronology_all_complete.csv',csvtext(records))
def resources(fresh):
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'],'scope')
    sel,prev,reps=cohorts()
    ok=set(sequence(subset(sel,prev)));items,prices,meta=receipts();win=wins(fresh)
    fields=['prompt_tokens','uncached','cached','completion_tokens','reasoning_tokens','total_tokens','nonreasoning_output','output_plus_reason_literal','cl100k_input','cl100k_output','cash_cny','accrued_cny','calls']
    stop=defaultdict(set);count=Counter();allq=defaultdict(Counter);full=defaultdict(Counter);early=defaultdict(Counter);rounds1=defaultdict(Counter)
    for tag in win:
        p,arm,ri,_=tag.split('.')
        stop[p,arm].add(int(ri[0])-(0 if arm=='prefix' else 2))
    for row in items:
        k=row['p'],row['arm'];count[k]+=1
        if k not in ok:continue
        j=int(row['r'])-(0 if k[1]=='prefix' else 2)
        nums={f:int(row[f]) for f in fields[:10]}
        pair=prices[int(row['id'])]
        nums.update(cash_cny=D(pair[0])/10**10,accrued_cny=D(pair[1])/10**10,calls=1)
        allq[k[0]].update(nums);full[k].update(nums);rounds1[k,j].update(nums)
        if j<=min(stop[k] or {3}):early[k].update(nums)
    checks=0
    for fn in ['rounds','questions','arms']:
        require(fhash(OLD/(fn+'.csv'))==H['checkpoint_22214/analysis/'+fn+'.csv'],'export integrity')
        for row in csvrows(OLD/(fn+'.csv')):
            k=row['p'],row.get('arm')
            if fn=='questions':sources={'':allq[k[0]]}
            elif fn=='rounds':sources={'':rounds1[k,int(row['within'])]}
            else:
                sources={'':full[k],'deploy_':early[k]}
                require(min(stop[k] or {0})==int(row['first']) and bool(stop[k])==bool(int(row['solved'])),'first proof')
            for pre,expected in sources.items():
                for fld in fields:
                    require(D(row[pre+fld])==expected[fld],'entry discrepancy');checks+=1
    for row in csvrows(ANA/'all_arms.csv'):
        require(count[row['p'],row['arm']]==int(row['received']),'all-arm occupancy');checks+=1
    require(checks==read(ANA/'Resources.json')['comparisons']==128750,'resource comparisons')
    views=[];public={}
    for arm in ARMS:
        for mode,mapping in [('full',full),('deploy',early)]:
            for front in (0,1):
                cost=Counter();solved=0
                for p in sel['selected']:
                    cost.update(mapping[p,arm]);solved+=int(bool(stop[p,arm]))
                    if front:cost.update(mapping[p,'prefix'])
                views.append(dict(arm=arm,mode=mode,include_prefix=front,n=150,solved=solved,**dict(cost)))
    write('analysis/resource_views.csv',csvtext(views))
    for mode in ['full','deploy']:
        members=[x for x in views if x['mode']==mode and not x['include_prefix']]
        z={k:sum(v[k] for v in members) for k in fields}
        for f in ['cash_cny','accrued_cny']:z[f]=format(z[f],'.10f')
        public[mode]=z
    require(public['full']['calls']==18000 and public['deploy']['calls']%4==0,'synchronization')
    if fresh:
        put(OUT/'ResourcePartial.json',dict(status='PARTIAL',gate=False,fresh_certificates=True,checks=checks,
            historical_repeats=13,primary=150,matched_calls=22120,differences=0,main_suffix_only=public,
            excludes_prefix=True,early_stop='end of first successful four-seat round',
            prices='original interim account allocation only; shared archived meter windows'))
    print('Resource fields',checks,'main-only calls',public['full']['calls'],public['deploy']['calls'],'fresh',fresh)
if __name__=='__main__':chronology();resources('--preview' not in sys.argv)
