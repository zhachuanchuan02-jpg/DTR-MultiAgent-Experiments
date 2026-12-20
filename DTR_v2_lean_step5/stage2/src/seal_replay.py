"""After all offline prefix checks, bind the immutable replay list and the private inventory."""
from design import *
import knowledge,team,csv
def freeze():
    require(__debug__ and not STOP.exists()and not CLOSED.exists()and not any(p.parent.name!='prefix'for p in STEP.glob('*/*/*.json')),'phase')
    plan=pinned();c=read(ROOT/'checks/checkpoint_00.json')
    assert c['ok']and c['plan']==sha(plan)
    for f,d in c['files'].items():assert fhash(ROOT/'checks'/f)==d
    selected=read(D/'selected.json');qs=case_map()
    assert c['runs']==len(qs)
    im=read(ROOT/'checks/N00Inputs.json')
    assert all(im['origins'][k]==team.load_frozen(q)['sha']for k,q in qs.items())
    facts,groups=knowledge.groups();put(D/'groups.json',groups,locked=True)
    with (A/'prefix_facts.csv').open('w')as f:
        w=csv.DictWriter(f,fieldnames=['id','alias','public','goal','proof_sha']);w.writeheader();w.writerows(facts)
    files=['data/'+name for name in ('groups.json','semantics.tsv','tip_review.json','review.tsv','selected.json','attempts.json')]
    files+=['analysis/'+name for name in ('prefix_facts.csv','semantic_lean.json','private_tactics.json')]
    files+=['checks/'+name for name in list(c['files'])+['checkpoint_00.json']]
    files+=['audit_env/WorkerExact.lean','audit_env/runlean','audit_env/lean-toolchain','lean_env/Stage2Semantics.lean','logs/Stage2Semantics.log']
    files+=['qa/'+p.name for p in sorted((ROOT/'qa').glob('sem_*.fragment'))]
    files+=['src/'+x+'.py'for x in ['knowledge','negative','review','ledger','clean','boundary_audit','rawcodec','seal_replay']]
    files+=['tests/counterbook.py','tests/checkpoint.py','data/transport_patch.json','src/recover.py','tests/transport_patch.py']
    pins={f:fhash(ROOT/f)for f in files}
    sequence=[list(x)for x in queue(plan,selected)]
    assert len(sequence)==len(set(map(tuple,sequence)))<=384
    summary=dict(plan=sha(plan),selected=fhash(D/'selected.json'),order=sequence,snapshots=im['origins'],groups=fhash(D/'groups.json'),
         precheck=fhash(ROOT/'checks/checkpoint_00.json'),review=fhash(D/'tip_review.json'),domains=dict(Counter(x['domain']for x in selected)))
    put(D/'split.json',summary,locked=True)
    for f in files:
        p=ROOT/f;assert not p.is_symlink()
        p.chmod(0o500 if f.endswith('runlean')else 0o400)
    put(D/'replay_lock.json',dict(utc=utctime(),split_sha=fhash(D/'split.json'),pins=pins),locked=True)
    print('Replay sealed',len(selected),len(sequence),'arms',summary['domains'],fhash(D/'split.json'))
if __name__=='__main__':freeze()
