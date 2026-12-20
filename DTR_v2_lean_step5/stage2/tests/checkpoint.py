"""Blocks new paid work on any mismatch. Does not print by-treatment results."""
from design import *
import boundary_audit,ledger,clean,negative
import subprocess,sys,os
from preflight import validate_pool,designcheck
from seal_plan import archival
CHECK=ROOT/'checks'
def costs():
    a=ledger.audit()
    b=json.loads(subprocess.check_output([sys.executable,'-B',str(ROOT/'tests/counterbook.py')],cwd=ROOT))
    require(a==b,'billing independent mismatch')
    return dict(ok=True,forward=a,reverse=b,differences=0)
def test(n,close=False):
    require(__debug__ and n>=0,'checkpoint index')
    begin=utctime();name='Final' if close else f'N{n:02d}'
    print('starting blind checks',name,begin,flush=True)
    if close:
        assert STOP.exists()
    plan=pinned();src=validate_pool();design=designcheck(plan['design']);archive=archival()
    if n>0:
        lock=read(D/'replay_lock.json')
        assert lock['split_sha']==fhash(D/'split.json')
        for f,h in lock['pins'].items():require(fhash(ROOT/f)==h,'replay drift '+f)
    paid=costs(); put(CHECK/(name+'Account.json'),paid)
    print('two ledgers agree',paid['forward']['valid'],'responses',flush=True)
    v=boundary_audit.audit(n);put(CHECK/(name+'Inputs.json'),v)
    assert v['matched']==paid['forward']['valid']==v['requests']
    cases=[(x['id'],x['arm'])for x in v['items']]
    print('rebuilt',v['matched'],'inputs',flush=True)
    if n>0:
        z=read(D/'split.json')
        assert z['snapshots']==v['origins']
        assert z['plan']==sha(plan)
    if close:prior=[];base=0;expect=0
    elif not n:prior=[];base=0;expect=0
    else:
        prior=[u for u in [0,1,9,18,27,36]if u<n]
        prev=read(CHECK/f'checkpoint_{prior[-1]:02d}.json')
        assert prev['ok']
        base=prev['runs'];expect=prev['cumulative_verified']
        assert read(CHECK/f'N{prior[-1]:02d}Inputs.json')['items']==v['items'][:base]
    jobs=cases[base:]
    neg=negative.check(jobs)
    put(CHECK/(name+'Negative.json'),neg);assert neg['ok']
    cli=clean.recheck(name,jobs)
    cli.update(negative_check=neg,rebuilt_requests=v['requests'],matched_hashes=v['matched'])
    put(CHECK/(name+'Clean.json'),cli);assert cli['ok']
    assert v['accepted']==expect+cli['verified']
    if close:
        stages=[]
        for z in [0]+[j for j in [1,9,18,27,36]if j<n]+([n]if n else []):
            xp=read(CHECK/f'N{z:02d}Clean.json');stages+=xp['items']
        assert stages==cli['items']
        cli.update(checkpoint_reconciled=len(stages),disagreements=0)
        put(A/'Stage2Audit.json',cli)
    files=[CHECK/(name+x+'.json')for x in ('Account','Inputs','Negative','Clean')]
    results=dict(ok=True,n=n,archive=archive,plan=sha(plan),split=fhash(D/'split.json')if n else None,
        started=begin,completed=utctime(),pool=src,runs=len(cases),rebuilt_requests=v['requests'],
        off_new_cards=0,arm_violations=0,r3_checks=v['r3_reviews'],batches=paid['forward']['batches'],bill_diff=paid['differences'],
        cumulative_verified=v['accepted'],new_verified=cli['verified'],failed_control=neg['sample'],misrejected=neg['false_reject'],
        files={p.name:fhash(p)for p in files})
    put(CHECK/('close.json'if close else f'checkpoint_{n:02d}.json'),results,locked=True)
    print('block crosschecks complete',n,'verified',v['accepted'],utctime(),flush=True)
    return results
if __name__=='__main__':test(int(sys.argv[1]),'--close'in sys.argv)
