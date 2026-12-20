"""Only the eight locked Gate 1.5 prefixes and at most 4 x 6 full replays."""
from team import *
from limits import *
from budget import Guard
from verifier import Worker
import sys,desk
DSET=ROOT/'data'
PLAN=DSET/'gate15_plan.json'
AUTH=DSET/'authorization.json'
def selected():
    q=read(DSET/'calibration.json');p=read(PLAN)
    require(sha(p)==(DSET/'gate15_plan.sha256').read_text().strip(),'lock hash')
    require(p['stage']=='Gate 1.5' and p['order']==[x['id'] for x in q] and len(q)==8,'queue')
    require(p['calibration']=={x['id']:x['decl_sha'] for x in q},'goal drift')
    require(p['arms']==list(ARMS[1:]) and p['options']==dict(effort='low',max_tokens=4096,temperature=.2,seed=True,format=2),'protocol')
    for path,h in p['hashes'].items():require(fhash(ROOT/path)==h,'locked component drift '+path)
    return q,p
def freeze_plan():
    require(not PLAN.exists(),'already locked')
    qs=read(DSET/'calibration.json')
    s=read(ROOT/'analysis/static_second.json')
    require(s['questions']==s['static']==8 and s['returncode']==s['error_lines']==0 and not s['unexpected_axioms'],'independent static')
    require(len(rows(DSET/'probe_screen.jsonl'))==8 and all(a['eligible'] for a in rows(DSET/'probe_screen.jsonl')),'screen')
    require(all(x['actual']==x['expected'] for x in read(LOG/'fixtures.json')) and read(LOG/'fixtures_exact.json')['ok'],'tests')
    paths=['src/'+s+'.py' for s in ['common','team','limits','budget','pilot','desk','verifier','select_probe','static_recheck']]
    paths+=['data/pool_manifest.csv','data/selection.tsv','data/probe_screen.jsonl','data/calibration.json','analysis/static_second.json','analysis/source_check.json',
        'lean_env/WorkerExact.lean','lean_env/runlean','lean_env/PoolStatic.lean','logs/fixtures.json','logs/fixtures_exact.json','PROTOCOL.md']
    p=dict(stage='Gate 1.5',timestamp=utctime(),order=[q['id'] for q in qs],options=dict(effort='low',max_tokens=4096,temperature=.2,seed=True,format=2),
       arms=list(ARMS[1:]),order_by_id={q['id']:arm_order(q['id']) for q in qs},reset_map={q['id']:list(mask2(q)) for q in qs},
       calibration={q['id']:q['decl_sha'] for q in qs},max_replies=384,ceiling=20,stop=18.5,cumulative_cap=35,inspection='first four unsolved without replacement',
       third_rule=R3_RULE,hashes={s:fhash(ROOT/s) for s in paths})
    put(PLAN,p,locked=True)
    (DSET/'gate15_plan.sha256').write_text(sha(p)+'\n')
    (DSET/'gate15_plan.sha256').chmod(0o400)
    selected()
    print(p['order'],sha(p),flush=True)
def eligible():
    qs,_=selected()
    return [q['id'] for q in qs if not load_frozen(q)['body']['solved']][:4]
def close_prefix():
    qs,p=selected()
    require(set(read(DSET/'tip_review.json'))==set(p['order']),'tip review')
    for q in qs:
        d=read(draft_path(q))
        require(d['q']==q and len(d['events'])==12,'draft binding')
        commit(d)
    ids=eligible()
    put(DSET/'inspection.json',ids,locked=True)
    seal=dict(inspection=ids,tip_review=fhash(DSET/'tip_review.json'),snapshots={q['id']:fhash(frozen_path(q)) for q in qs},
        order=[[i,a] for i in ids for a in p['order_by_id'][i]])
    put(DSET/'frozen_order.json',seal,locked=True)
    print('selected',ids,sha(seal))
def execute(stage):
    allowed()
    qs,p=selected()
    require(read(AUTH)['plan']==sha(p) and read(AUTH)['only']=='Gate 1.5','missing approval')
    if stage=='prefix':
        todo=[(q,'prefix') for q in qs if not draft_path(q).exists()]
    else:
        require(stage=='suffix' and read(DSET/'inspection.json')==eligible(),'eligibility order')
        b=read(DSET/'frozen_order.json')
        require(b['tip_review']==fhash(DSET/'tip_review.json') and b['inspection']==eligible(),'tip review integrity')
        require(read(ROOT/'analysis/prefix_inputs.json')['requests']==96,'audit prefixes first')
        todo=[(q,a) for q in qs if q['id'] in eligible() for a in arm_order(q['id']) if not event_path(q,a).exists()]
        require(len(todo)<=24,'quota')
    if not todo:return
    with Guard(4) as g, Worker(exact=True) as w:
        for q,a in todo:
            allowed()
            require(w.static(q).get('type_hash')==q['type_hash'],'type drift')
            print('starting',q['id'],a,utctime(),flush=True)
            run(q,a,w,g,p['options'])
if __name__=='__main__':
    action=sys.argv[1]
    try:
        if action=='lock':freeze_plan()
        elif action=='commit':close_prefix()
        elif action in ('prefix','suffix'):execute(action)
        else:raise ValueError('no other stages')
    except BudgetStop as e:
        print('STOP',str(e),flush=True);desk.cost('Gate1_5_stop');sys.exit(4)
