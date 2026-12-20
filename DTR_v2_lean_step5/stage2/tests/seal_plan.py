from preflight import *
from design import *
def archival():
    roots=[(PRIOR.parent/'DTR_v1','SHA256SUMS',88),(PRIOR,'GATE1_5_SHA256SUMS',757),(PRIOR/'gate15/history','SHA256SUMS',916)]
    counts=[]
    for rt,name,n in roots:
        files=(rt/name).read_text().splitlines()
        assert len(files)==n
        for s in files:
            h,k=s.split('  ',1)
            src=(PRIOR if n==916 and k!='PROGRESS.md'else rt)/k
            require(fhash(src)==h,'archive drift')
        counts.append(n)
    return counts
def main():
    assert __debug__ and not AUTH.exists() and not (LOG/'billing.jsonl').exists() and not desk.locked()
    sys.addaudithook(lambda event,args:require(not event.startswith('socket.'),'offline only'))
    pre=check();pre['archive']=archival()
    for f in sorted((ROOT/'src').glob('*.py')):compile(f.read_text(),str(f),'exec')
    put(D/'preflight.json',dict(pre,utc=utctime()),locked=True)
    files=['PROTOCOL.md','tests/preflight.py','tests/seal_plan.py','tests/fixtures.py','tests/exact_deps.py','qa/dependency_header.leanpart','analysis/static_second.json','logs/static_second.log','logs/fixtures.json','logs/fixtures_exact.json','lean_env/WorkerExact.lean','lean_env/runlean','lean_env/lean-toolchain','lean_env/PoolStatic.lean']
    files+=['data/'+s for s in ('selection.tsv','pool.json','pool_manifest.csv','screen.jsonl','screen2.jsonl','Valid.lean','FormalMATH_all.json','preflight.json')]
    files+=['data/tokenizer/'+x.name for x in (D/'tokenizer').glob('*')]
    files+=['src/'+s+'.py'for s in 'common inventory build_pool pool roundscreen static_recheck verifier design team run spending desk transport'.split()]
    plan=dict(stage='Stage 2 B+',approval='B+ only, stop at Gate 2',utc=utctime(),hashes={k:fhash(ROOT/k)for k in files},design=layout(list(qmap().values())),arms=list(ARMS),options=OPTIONS,roles=team.ROLES,system=team.template(OPTIONS),round3=team.R3_RULE,primary='one-sided exact paired IUT on2 > on0 and on2 > on4',secondary='centered paired 20000 cluster bootstrap Holm',bootseed=20261214,checkpoints=[1,9,18,27,36],cost_stop=270,cost_hard=300,max_prefix=108,max_enrolled=36,max_repeat=12,model='step-5',max_effective=5904)
    put(D/'plan.json',plan,locked=True)
    f=D/'plan.sha256'; f.write_text(sha(plan)+'\n'); f.chmod(0o400)
    assert plan==pinned()
    for k in files:
        f=ROOT/k
        if not f.is_symlink() and not k.startswith('data/tokenizer/'):f.chmod(0o500 if k.endswith('/runlean') else 0o400)
    put(AUTH,dict(sha=sha(plan),preflight=fhash(D/'preflight.json'),utc=utctime(),only='stage2_Bplus'),locked=True)
    print('offline preflight passed',pre,'sha256',sha(plan))
if __name__=='__main__':main()
