from pool import *
import csv
KEYS=['id','decl_sha','type_hash','raw_sha','alpha_sha','skeleton_sha','family']
def select():
    review=list(csv.DictReader((D/'selection.tsv').open(),delimiter='\t'))
    base=ROOT.parent/'data'
    old=read(base/'calibration.json')+read(base/'held_out.json')
    seen=set((base/'shortlist.txt').read_text().split())
    qs={x['id']:x for x in frame()}
    picks=[qs[r['id']] for r in review]
    require(len(old)==100 and len(seen)==369 and len(picks)==8,'count')
    require(not seen.intersection(r['id'] for r in picks),'old screen')
    require(sorted(collections.Counter(r['domain'] for r in review).values())==[2]*4,'balance')
    screen(picks,D/'probe_screen.jsonl')
    tests={x['id']:x for x in rows(D/'probe_screen.jsonl')}
    batch=[]
    for q,r in zip(picks,review):
        a=tests[q['id']]
        require(a['eligible'] and q['decl_sha']==a['decl_sha'] and set(a['tests'])==set(TRIVIAL) and all(x['status']=='fail' for x in a['tests'].values()),'failed '+q['id'])
        batch.append({**q,**r,'type_hash':a['type_hash'],'alpha_sha':sha(normal(q)),'skeleton_sha':sha(normal(q,True)),'split':'gate15'})
    counts={k:len({str(q[k]) for q in old+batch}) for k in KEYS}
    require(set(counts.values())=={108},'overlap '+str(counts))
    put(D/'calibration.json',batch,locked=True)
    put(ROOT/'analysis/source_check.json',dict(old_screen=369,excluded=100,new=8,checks=64,distinct=counts,order=[x['id'] for x in batch],original_manifest=fhash(base/'pool_manifest.csv'),sources={'miniF2F':MINI,'FormalMATH':FORM}))
    with (D/'pool_manifest.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(batch[0]));w.writeheader();w.writerows(batch)
    print('Eligibility and overlap checked',counts,utctime())
if __name__=='__main__':select()
