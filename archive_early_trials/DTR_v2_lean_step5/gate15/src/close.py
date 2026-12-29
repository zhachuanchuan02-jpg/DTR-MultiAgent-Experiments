"""Final non-generating checkpoint and permanent local Gate 1.5 lock."""
from pilot import *
from unittest.mock import patch
import fcntl
def seal():
    qs,p=selected()
    with (LOG/'dispatch.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        require(not GATE.exists(),'already locked')
        ids=eligible();require(ids==read(DSET/'inspection.json'),'unexpected group')
        expected={(q['id'],'prefix') for q in qs}|{(j,a) for j in ids for a in ARMS[1:]}
        files=list((LOG/'runs').glob('*/*.json'))
        require(expected=={(f.parent.name,f.stem) for f in files},'not completed')
        require(all(len(read(f)['events'])==12 for f in files),'short arm')
        nc=len(list(STEP.glob('*/*/*.json')))
        require(nc==len(expected)*12<=384,'replies')
        bills=rows(LOG/'billing.jsonl')
        require(bills[-1]['success_calls']-bills[0]['success_calls']==nc,'meter receipts')
        require(read(DSET/'semantic_lock.json')['utc']<min([read(f)['utc_start'] for f in STEP.glob('*/*/*.json') if f.parent.name!='prefix'] or [utctime()]),'review order')
        z=inspect(bills)
        put(GATE,dict(closed=True,dispatch='disabled',closed_utc=utctime(),authorized_next_stages=[],
            allowed_questions=8,inspection=ids,complete_runs=len(expected),responses=nc,amount_high_observed_including_old_tail=str(z['high']),
            ceiling_increment=20,ceiling_project=35,main=False,plan_sha=sha(p),gate1_lock_sha=fhash(OLD),
            run_hash=sha({str(f.relative_to(LOG)):fhash(f) for f in files})),locked=True)
        print('Locked',len(expected),'runs',nc,'responses')
def off():
    before=fhash(LOG/'billing.jsonl')
    require(read(GATE)['closed'] and read(OLD)['closed'],'locks')
    with patch.object(desk,'config',side_effect=AssertionError('credential disabled')),patch.object(desk.urllib.request,'build_opener',side_effect=AssertionError('network disabled')):
        blocked=0
        for f in (lambda: execute('prefix'),lambda:execute('suffix'),lambda:desk.request({'model':'disabled'})):
            try:f()
            except (ValueError,RuntimeError) as e:
                require('closed' in str(e).lower(),'different error')
                blocked+=1
        require(blocked==3 and before==fhash(LOG/'billing.jsonl'),'lock failure')
    put(ROOT/'analysis/closed_check.json',dict(locked=True,blocked_entrypoints=blocked,billing_unchanged=True,gate1_original_unchanged=fhash(OLD)==fhash(ROOT/'history/GATE1_CLOSED')))
    print('all three dispatch tests blocked before credentials')
if __name__=='__main__':
    if not GATE.exists():seal()
    off()
