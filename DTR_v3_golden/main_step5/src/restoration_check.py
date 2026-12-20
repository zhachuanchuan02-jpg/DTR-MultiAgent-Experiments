"""Independent read-only reconciliation around the 22,214-response checkpoint.
Only reads the authorized main experiment and its archived copy. No network.
"""
from common import *
from resume_manifest import reconcile
from isolation import check_old
from itertools import zip_longest
BASE=ROOT/'checkpoint_22214'
COPY=BASE/'pre_resume/main_step5'
EXPECTED='03b38cced2fa52f213b7fe8290a67e55496a034b920f084f13fd53bb92c7d893'
def verify_backup():
    require(fhash(COPY/'SHA256SUMS')==fhash(BASE/'SHA256SUMS')==EXPECTED,'historical index')
    seen=set()
    for line in (COPY/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        target=COPY/name
        require(name not in seen and not target.is_symlink() and target.resolve().is_relative_to(COPY.parent),'invalid copy')
        with target.open('rb') as f:
            h=hashlib.sha256()
            for chunk in iter(lambda:f.read(1<<20),b''):h.update(chunk)
        require(h.hexdigest()==digest,'archive member changed')
        seen.add(name)
    require(len(seen)==8143,'copy size')
    for k in ['../MAIN_STEP5_REPORT.md','../STAGE3_PRIOR_PLAN.md','PROGRESS.md']:
        require(fhash(BASE/Path(k).name)==fhash(COPY/k),'checkpoint report')
    require(fhash(COPY/'DISPATCH_STOPPED')==fhash(BASE/'STOP_RECORD.json')==fhash(BASE/'DISPATCH_STOPPED.pre_resume'),'pause altered')
    for k in ['data/plan.json','data/selection.json','src/engine_cooldown.py','src/ledger_receipts.py','src/resume_cooldown.py','src/resume_manifest.py','src/postrun.py','src/single_missing.py','control/DECISIONS.md']:
        require(fhash(COPY/k)==fhash(ROOT/k),'precommit changed')
    return len(seen)
def comparisons(old,new):
    equal={}
    for tab in ['seats','usage','waves','meters']:
        high=old.execute('select max(id) from '+tab).fetchone()[0]
        sql='select * from '+tab+' where id<=? order by id'
        n=0
        for a,b in zip_longest(old.execute(sql,(high,)),new.execute(sql,(high,))):
            require(a is not None and b is not None and tuple(a)==tuple(b),'old row changed in '+tab)
            n+=1
        equal[tab]=n
    require(equal['seats']==equal['usage']==22312,'prior evidence')
    return equal
def run():
    end=read(EV/'inference_complete.json')
    require(end['valid']==22720 and read(ROOT/'DISPATCH_STOPPED')['reason']=='all authorised seats complete','unexpected final stop')
    nbackup=verify_backup()
    prior=read(BASE/'preflight_restoration.json')
    old=sqlite3.connect((COPY/'logs/main.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    new=dbopen()
    same=comparisons(old,new)
    scope=reconcile(new)
    target=csvrows(BASE/'analysis/missing_seats.csv')
    done={};codes=Counter();qcounts=Counter();recovered=0;times=[]
    for z in new.execute('select * from seats join usage using(id) where id>22312 order by id'):
        k=(z['p'],z['arm'],z['r'],z['i'])
        require(k not in done and z['arm'].startswith('rep_') and z['status'] in {'ok','failed'},'invalid new attempt')
        codes[z['code']]+=1;times.append((z['begin'],z['end']))
        if z['status']=='ok':
            require(z['code']==200 and sha(json.loads(z['answer']))==z['response_sha'] and sha(json.loads(z['request']))==z['reqsha'],'response bytes')
            done[k]=z;qcounts[z['p']]+=1
    require(403 not in codes and qcounts==dict(M147=100,M151=69,M153=97,M217=120,M293=120),'unexpected restored slots')
    rec=[]
    for t in target:
        key=(t['p'],t['arm'],int(t['r']),int(t['seat']))
        z=done[key]
        if t['previous_attempt_ids']:
            for rid in t['previous_attempt_ids'].split():
                oldsha=old.execute('select reqsha from seats join usage using(id) where id=? and code=403',(int(rid),)).fetchone()
                require(oldsha==(z['reqsha'],),'changed declined request')
            recovered+=1
        require(t['frozen_sha']==selection()['origins'][t['p']],'frozen state')
        rec.append(dict(**t,new_id=z['id'],request_sha=z['reqsha'],response_sha=z['response_sha'],total_tokens=z['total']))
    require(recovered==6 and len(rec)==len(done)==506,'recovery coverage')
    table(ANA/'restored_seats.csv',rec)
    repeat=selection()['repeated']
    require(len(repeat)==18 and all(new.execute("select count(*) from seats where p=? and arm like 'rep_%' and status='ok'",(p,)).fetchone()[0]==120 for p in repeat),'incomplete repeat')
    rawsum=new.execute("select sum(prompt-cached),sum(cached),sum(completion),sum(reasoning),sum(total) from usage where id>22312 and code=200").fetchone()
    require(sum(rawsum[:3])==rawsum[-1] and rawsum[-1]+57699492==new.execute('select total from totals').fetchone()[0],'token bridge')
    begin=read(BASE/'STOP_RECORD.json')['at']
    restart=next(x.split()[0] for x in (LOG/'execution.log').read_text().splitlines() if 'main initialization' in x and x.split()[0]>begin)
    require(begin<prior['utc']<restart<min(a for a,b in times),'restoration chronology')
    events=sorted([(a,1) for a,b in times]+[(b,-1) for a,b in times])
    peak=max(accumulate(i for _,i in events));require(peak<=12,'seat peak')
    import interrupt_audit
    extra=interrupt_audit.verify(new,rows(LOG/'cost.jsonl'))
    require(extra['new_successes']==330 and extra['unchanged_successes']==22390,'interruption audit')
    lock=read(BASE/'audit/resume_boundary.json')
    summary=dict(status='PASS',interruption=extra,subsequent_mapping=fhash(ANA/'last_330.csv'),previous_index=EXPECTED,backup_verified=nbackup,previous_rows_identical=same,scope=scope,
        by_question=dict(qcounts),preexisting_403_slots=recovered,restored_attempts=sum(codes.values()),http=dict(codes),
        restart=restart,complete=end['utc'],pause_at=begin,restoration_seconds=seconds(restart,end['utc']),
        suspension_seconds=seconds(begin,restart),peak_inflight=peak,restored_tokens=list(rawsum),repeats=len(repeat),
        previous_balance=prior['balance'],previous_usage=prior['cost']['used'],previous_success_digest=lock['cohort_sha'],
        pending_hash=lock['pending_hash'],mapping=fhash(ANA/'restored_seats.csv'),legacy_metadata=check_old(),stage3_calls=0)
    put(ANA/'RestorationAudit.json',summary,locked=True)
    old.close();new.close()
    print('restored',scope,'identical rows',same,'HTTP',codes,'tokens',list(rawsum))
if __name__=='__main__':run()

