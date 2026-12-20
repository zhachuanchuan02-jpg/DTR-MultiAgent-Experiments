"""Offline, seal-bound verification. The original design files never act as dispatch credentials."""
from common import *
from design import validate,PINS
DEPENDENCIES={
'/Users/chen/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean':'1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554',
str(V2/'lean_env/mathlib/.lake/build/lib/lean/Mathlib.olean'):'35ab1ec9b0fad25ed6f1f267d045812c90505d81472bcaafb6b93d0e05938ff7',
str(V2/'lean_env/mathlib/lean-toolchain'):'3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71'}
def chosen():
    listed=['py','run_stage3.py','audit_stage3.py','lean_env/runlean','README.md']
    for pattern in ['src/*.py','tests/*.py','lean_env/*.lean','data/*.json','tokenizer/*']:
        listed.extend(str(p.relative_to(ROOT)) for p in ROOT.glob(pattern)if p.is_file())
    return sorted(listed)
def evidence():
    return ['sealed/'+n+'.json' for n in ('policy_tests','protocol_tests','fault_tests','lean_tests','dry_result','safety_tests','reconcile','disconnect_recovery','disconnect_finance','h030_tests')]
def shaindex(files):return ''.join(fhash(ROOT/n)+'  '+n+'\n' for n in files)
def sanity(folder='sealed'):
    qs=validate()
    for p,d in DEPENDENCIES.items():require(fhash(p)==d,'runtime changed')
    tests={Path(p).stem:read(ROOT/folder/Path(p).name) for p in evidence()}
    require(tests['policy_tests']['status']=='PASS' and tests['protocol_tests']['passed'],'offline regression')
    require(tests['lean_tests']['all_workers_reaped'] and len(tests['lean_tests']['static'])==80,'Lean validation')
    require(tests['dry_result']['status']=='SYNTHETIC_PASS' and not tests['dry_result']['live_data'],'synthetic gate')
    require(tests['safety_tests']['passed'] and not tests['safety_tests']['network_calls'],'safety gate')
    recovery=tests['disconnect_recovery'];financial=tests['disconnect_finance']
    require(recovery['status']=='PASS' and recovery['http_calls']==recovery['credentials']==0 and
        recovery['simulated_checkpoint']['repaid_successes']==0 and financial['disconnect_finance']=='PASS' and
        financial['network_calls']==0,'disconnect tests')
    h=tests['h030_tests']
    require(h['status']=='PASS' and h['all_workers_reaped'] and h['credential_reads']==h['network_calls']==0
            and h['restored_ok']==2100 and h['new_waves']==0
            and h['cached']==[2096,2097,2098,2099] and h['verdict']==[True,False,True,True]
            and h['synthetic_negative_cases']==11 and h['legacy_goals_certified']==271
            and h['legacy_with_dependencies']==78,'H030 regression')
    require(h['legacy']['prefixes']==80 and h['legacy']['suffixes']==120 and h['legacy']['seats']==2080
            and h['combined']['suffixes']==121 and h['combined']['seats']==2092,'legacy replay')
    lock=qs['H030']
    require(h['diagnosis']['decl']==lock['decl_sha'] and
            h['diagnosis']['base']==lock['type_hash'] and h['diagnosis']['worker_closed'],'H030 diagnosis')
    goals=[x for x in h['certified'] if x['kind']=='full']
    require(len(h['certified'])==6 and [x['id'] for x in goals]==[2096,2098,2099]
            and all(x['base_type_hash']==lock['type_hash'] for x in goals)
            and [x['type_hash'] for x in goals]==[lock['type_hash'],'3661491115','2528690000'],'H030 certification')
    dry=tests['dry_result']
    require(dry['reaped'] and len(dry['tuple_certified'])==4 and dry['http_calls']==dry['credential_reads']==0,'offline integrity')
    require(tests['reconcile']['passed'] and tests['reconcile']['inputs']==dry['layers']['inputs'] and
        tests['reconcile']['stats_hash']==dry['layers']['statistics']['path_b_sha256'],'reconciliation')
    require(dry['layers']['kernel']['accepted']==dry['layers']['kernel']['certified'] and not dry['layers']['kernel']['unexpected_passes'],'kernel integrity')
    for p,q in qs.items():
        check=tests['lean_tests']['static'][p]
        require(check==dict(type_hash=q['type_hash'],decl_sha=q['decl_sha'],forallKernel=True),'static verification drift')
    return qs
def verify():
    require((ROOT/'SHA256SUMS').read_text()==shaindex(chosen()+evidence()+['OFFLINE_ACCEPTANCE.json']),'release hash mismatch')
    doc=read(ROOT/'OFFLINE_ACCEPTANCE.json')
    require(doc['deps']==DEPENDENCIES and doc['plan']==fhash(DATA/'plan.json') and doc['evidence']=={n:fhash(ROOT/n) for n in evidence()} and doc['inputs']==PINS and doc['code_manifest']==sha(shaindex(chosen())) and doc['status']=='OFFLINE_ACCEPTED' and doc['offline_api_calls']==0 and not doc['dispatch_authorized_by_certificate'],'offline seal mismatch')
    return sanity()
def publish():
    # This maintenance seal may only be issued at the exact offline H030 checkpoint.
    root=ROOT/'offline/h030'
    before=root/'before'
    previous='990de4100bd4030d33417745313e79276652c5a1dabc41f7c4197d2f2decf189'
    require(fhash(ROOT/'SHA256SUMS')==fhash(before/'SHA256SUMS')==previous,'old release not pinned')
    changes={'README.md','lean_env/WorkerExact.lean','lean_env/CertifyNamed.lean','src/verifier.py',
             'src/replay.py','src/freeze.py','tests/disconnect_recovery.py'}
    old=set()
    for row in (before/'SHA256SUMS').read_text().splitlines():
        h,n=row.split('  ',1)
        old.add(n)
        require(fhash(before/n)==h,'old release damaged')
        if n not in changes:require(fhash(ROOT/n)==h,'out-of-scope changes')
    require(len(old)==44 and set(chosen()+evidence()+['OFFLINE_ACCEPTANCE.json'])==
            old|{'tests/h030_matchers.py','sealed/h030_tests.json'},'release scope')
    index=root/'live_before.sha256'
    h=read(ROOT/'offline/h030_tests.json')
    require(fhash(index)==h['protected_index']=='c298e8577d0b88ac16a1f4aa5846a13ca4324fcf5c7edf8395c452974b835324','live snapshot')
    live=ROOT/'live'
    files=sorted(str(p.relative_to(ROOT)) for p in live.rglob('*') if p.is_file())
    require(len(files)==h['files']==5346 and not any(p.is_symlink() for p in live.rglob('*'))
            and shaindex(files)==index.read_text(),'live file set or contents changed')
    require(fhash(live/'run.sqlite')==h['ledger']=='be5fef2b48e5ec889e368c142779f8eeba9caf6f94183364b95d915e5daf0b7c','ledger drift')
    require(not any(os.path.lexists(d/n) for d in (ROOT,live) for n in
            ('DISPATCH_STOPPED','INFERENCE_COMPLETE.json','STAGE3_ACCEPTANCE.json','STAGE3_ACCEPTANCE','RECONCILIATION_BLOCKED')),'unexpected stage status')
    qs=sanity('offline')
    for f in evidence():
        put(ROOT/f,read(ROOT/'offline'/Path(f).name))
    doc=dict(status='OFFLINE_ACCEPTED',utc=utctime(),live_started=True,accepted_mode='offline H030 matcher repair',
       offline_api_calls=0,credential_reads=0,previous_release=previous,dispatch_authorized_by_certificate=False,
       repair_checkpoint=dict(ok=2100,failed=7,unknown=[],ledger=h['ledger'],protected_index=h['protected_index'],
           live_files=len(files),prefixes=80,complete_arms=120,progress_arms=119,cached_seats=h['cached']),
       questions=len(qs),network_calls=0,inputs=PINS,deps=DEPENDENCIES,plan=fhash(DATA/'plan.json'),
       code_manifest=sha(shaindex(chosen())),evidence={s:fhash(ROOT/s) for s in evidence()})
    put(ROOT/'OFFLINE_ACCEPTANCE.json',doc)
    (ROOT/'SHA256SUMS').write_text(shaindex(chosen()+evidence()+['OFFLINE_ACCEPTANCE.json']))
    verify()
if __name__=='__main__':
    import sys
    def guard(ev,args):
        if ev.startswith('socket.') or ev=='subprocess.Popen':raise PermissionError('strictly offline')
    sys.addaudithook(guard)
    publish()
