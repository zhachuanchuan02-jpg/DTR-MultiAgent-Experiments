"""P2 sensitivity to unresolved technical failures. Requires actual assignment and a row for every job.
Use status=missing, slot_hits empty for unresolved jobs. Never interpret absent lines as data.
Only the H3 family (3 paired intersection-union tests) is bounded, not shape, mediation or costs.
"""
import csv,json,argparse
from pathlib import Path
import numpy as np
from make_plan import ensure
from allocate import read_lock
from analyse import primary

def h3(x):
    p=primary(x)
    return dict(n=len(x),delta={f'{k}-{e}':p['directed_differences'][f'{k}-{e}']['risk_diff']
                      for k in (1,2,3) for e in (0,4)},holm=p['holm'],H3=p['H3_doses'])
def bounds(source,eligible,lock,full_off=False):
    ids=[k.strip() for k in Path(eligible).read_text(encoding='utf-8-sig').splitlines() if k.strip()]
    roster,engine,digest=read_lock(lock,ids,'P2',full_off)
    jobs={(fid,q['id']):q for fid,d in roster.items() for q in d['jobs']}
    cell=set();index={v:i for i,v in enumerate(ids)}
    x=np.full((len(ids),5),np.nan);unresolved=0
    with Path(source).open(encoding='utf-8-sig',newline='') as f:
        for r in csv.DictReader(f):
            key=(r['family_id'],r['job_id'])
            ensure(key in jobs,'unknown or duplicated job')
            j=jobs.pop(key)
            ensure(r['cell'] and roster[key[0]]['snapshot_id']==r['snapshot_id'],'wrong snapshot or cell')
            ensure((r['mode'],int(r['block']),int(r['g']),int(r['mask']))==(j['mode'],j['block'],j['g'],j['mask']),'wrong assignment')
            cell.add(r['cell'])
            if r['status']=='missing':
                ensure(r['slot_hits']=='','missing requires empty hits')
                unresolved+=1
                continue
            v=r['slot_hits']
            ensure(r['status']=='ok' and len(v)==4 and set(v)<=set('01'),'invalid status or hits')
            if j['id'].startswith('on.'):x[index[key[0]],j['k']]=int('1' in v)
    ensure(not jobs and len(cell)==1,'missing job or mixed cells')
    lost=np.isnan(x)
    worst=np.where(lost,[1,0,0,0,1],x);best=np.where(lost,[0,1,1,1,0],x)
    clean=x[~lost.any(axis=1)]
    complete=h3(clean) if len(clean) else None
    lo,hi=h3(worst),h3(best)
    return dict(assignment=digest,engine=engine,cell=next(iter(cell)),unresolved_jobs=unresolved,
        main_missing_by_k=lost.sum(axis=0).tolist(),complete_main_blocks=complete,least_favorable=lo,
        most_favorable=hi,stable_H3=sorted(set(complete['H3'] if complete else []) & set(lo['H3'])),
        scope='H3 only. Worst and best completions bound differences. Complete blocks can be selected. Check all deviations before interpretation.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input');p.add_argument('eligible');p.add_argument('allocation');p.add_argument('out')
    p.add_argument('--full-off',action='store_true')
    a=p.parse_args()
    with Path(a.out).open('x',encoding='utf-8') as f:
        f.write(json.dumps(bounds(a.input,a.eligible,a.allocation,a.full_off),indent=2,allow_nan=False)+'\n')

