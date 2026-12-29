"""Offline append-only registration and clearance. No model transport."""
from prepare import *
from audit_stage2 import Engine,ReadOnly,reconstruct,audit_costs,seal_evidence
from expansion.build import build,compare_v3,EXCLUSIONS,lines

ARCHIVE='expansion/archive/'
BEFORE='60b4ef81c36dfa9add2a8660ac1590139daafc7d58a650a583b6d1fc0617b1a7'
PARENT='3d827364ab2f0049c199eda80da49e06d093691b2e88912eaaa4e8baed81632c'
QUOTAS=dict(alg=8,dis=16,fun=13,num=12)
MARKER='state/shortfall.json'
RETIRED_MARKER='expansion/original-state-shortfall.json'
CLEAR='expansion/activation.json'

def artifacts(s):
    files=('expansion_pool.jsonl','manifest.csv','provenance_private.jsonl','screening.json','baseline_records.json')
    hashes={n:sha(s.raw('expansion/'+n)) for n in files}
    require(s.raw('expansion/SHA256SUMS')==''.join(f'{hashes[n]}  {n}\n' for n in sorted(files)).encode(),'expansion checksum')
    return hashes

def checkpoint(s):
    prior=check_sha(s.get(ARCHIVE+'before.json'),'pre-expansion')
    require(sha(prior['files'])==BEFORE and prior['plan']==RECONNECT_PLAN,'old inventory changed')
    for f,h in prior['files'].items():
        if f=='locks/A.lean-timeout-v1.json':require(h==PARENT,'wrong chain parent')
        if f==MARKER:f=ARCHIVE+'shortfall.json'
        require(sha(s.raw(f))==h,'pre-expansion drift '+f)
    return prior

def validate_bound(s,original,inputs):
    lock=check_sha(s.get(EXPANSION_LOCK),'A expansion')
    require(lock['previous_sha']==PARENT and lock['files']==artifacts(s) and lock['limits']==EXPANSION_LIMITS
            and lock['original_index_sha']==sha(original['index']) and lock['slots_sha']==sha(original['slots'])
            and lock['before_manifest']==sha(s.raw(ARCHIVE+'before.json')) and lock['prior_segments']==3
            and lock['shortfall_sha']==sha(s.raw(ARCHIVE+'shortfall.json')),'expansion lock drift')
    ep,ei=expanded_plan(original,inputs,lock['prior_segments'])
    require(lock['queue']==ep['index'][120:] and lock['expansion']==ep['expansion']
            and ep['index'][:120]==original['index'] and ep['slots']==original['slots'],'extension design drift')
    return ep,ei

def replay_boundary(s,p,i):
    e=Engine(s,p,i,pool_rows(p),'wave1',ReadOnly(False),None)
    e.restore()
    a=reconstruct(e);b=audit_costs(e)
    require(a['seats']==b['formal']==e.committed==960 and len(e.snaps)==120 and not e.b and not e.c
            and len(e.segments)==3 and b['unknown']==a['anomalies']==b['anomalies']==0,'not original boundary')
    require(b['attempts']==995 and len(e.ledger.used)==995 and not b['extra'],'prior attempts')
    require(all(q.startswith('V4M') for q in e.snaps),'unexpected expansion result')
    return e,seal_evidence(e)

def register(s):
    require(not s.synthetic and not s.has(EXPANSION_LOCK),'already registered',Amendment)
    previous=s.raw(TIMEOUT_LOCK)
    require(sha(previous)==PARENT,'wrong parent')
    root=check_sha(s.get('locks/A.json'),'A')
    inputs=s.get('config/blind_index.json')
    require(sha(root)==RECONNECT_PLAN and verify_old()==root['objects'] and lean_version()==root['lean'],'baseline')
    require(sha(inputs)==root['inputs_sha'] and s.raw('locks/A.sha256')==(sha(s.raw('locks/A.json'))+'  A.json\n').encode(),'A identity')
    verify_design(root,inputs)
    original,seal=replay_boundary(s,root,inputs)
    shortfall=s.get(MARKER)
    require(shortfall==gap_table(root,original.snaps) and shortfall['domains']==QUOTAS and shortfall['N']==49,'shortfall')
    require(s.raw(ARCHIVE+'shortfall.json')==s.raw(MARKER),'frozen shortfall mismatch')
    prior=checkpoint(s)
    code=code_hashes();old=prior['code']
    require(sha(old)==check_sha(s.get(TIMEOUT_LOCK),'parent')['code_sha'] and set(old)<=set(code) and
            {k for k in code if code[k]!=old.get(k)}==EXPANSION_FILES,'code delta')
    qual=qualification(dict(root,code=code))
    suite=check_sha(s.get('tests/qualification-'+sha(code)[:16]+'.json'),'suite')
    require(suite['network_allowed'] is False and suite['expansion']==expansion_test(s,code),'extension acceptance')
    details,meta=build()
    require(details['static']==80 and details['tactic_failures']==800,'screening')
    clearance=compare_v3(meta) if EXCLUSIONS.exists() else None
    ep,ei=expanded_plan(root,inputs,3)
    e,after=replay_boundary(s,ep,ei)
    require(after==seal,'old trajectory divergence')
    done,_,batch,slots,gap=screen_history(ep['index'],ep['slots'],e.snaps)
    require(len(done)==120 and len(batch)==4 and all(q.startswith('V4X') for q in batch) and len(slots)==49 and len(gap)==23,'extension boundary')
    patch=dict(plan=sha(root),previous_sha=PARENT,prior_code=sha(old),code_sha=sha(code),
       changes={n:code[n] for n in EXPANSION_FILES},qualification=qual,limits=EXPANSION_LIMITS,prior_segments=3,
       purpose='User-approved 80-question extension after 49 eligible of 120. Activation requires independent exclusion of all 440 legacy tasks.',
       prior_attempts=995,prior_committed=960,eligible=QUOTAS,required={k:18-v for k,v in QUOTAS.items()},
       prior_evidence_sha=seal,before_manifest=sha(s.raw(ARCHIVE+'before.json')),shortfall_sha=sha(s.raw(MARKER)),
       original_index_sha=sha(root['index']),slots_sha=sha(root['slots']),queue=ep['index'][120:],expansion=ep['expansion'],
       files=artifacts(s),screening=details,v3_at_registration=clearance,activation_file=CLEAR,
       status='conditional until activation.json validates',real_model_calls=0)
    class Proposed(Store):
        def files(self,pattern):
            return super().files(pattern)+([EXPANSION_LOCK] if pattern=='locks/A.*.json' else [])
        def has(self,f):return f==EXPANSION_LOCK or super().has(f)
        def get(self,f):return sealed(patch) if f==EXPANSION_LOCK else super().get(f)
        def raw(self,f):return (canonical(sealed(patch))+'\n').encode() if f==EXPANSION_LOCK else super().raw(f)
    require(load_plan(Proposed())==(ep,ei),'proposed chain')
    s.put(EXPANSION_LOCK,sealed(patch))
    require(load_plan(s)==(ep,ei),'published chain')
    print('A.expansion-v1.json',amendment_sha(s),'original receipts',e.committed)
    if clearance:activate(s)
    else:print('PENDING 440 legacy exclusion rows. Shortfall retained. No dispatch.')

def expansion_test(s,code):
    result=check_sha(s.get('tests/expansion-'+sha(code)[:16]+'.json'),'expansion test')
    require(result['synthetic'] and result['code_sha']==sha(code) and result['prior']==960 and result['differences']==0 and
            result['real_model_calls']==0 and result['cohorts']=={'V4M':49,'V4X':23},'expansion test mismatch')
    return result

def activate(s):
    p,i=load_plan(s)
    lock=check_sha(s.get(EXPANSION_LOCK),'expansion')
    require(verify_old()==p['objects'],'legacy drift')
    checkpoint(s)
    _,digest=replay_boundary(s,p,i)
    require(digest==lock['prior_evidence_sha'],'trajectory drift')
    require(s.raw(MARKER)==s.raw(ARCHIVE+'shortfall.json'),'shortfall mismatch')
    _,meta=build()
    exclusion=compare_v3(meta)
    require(lock['v3_at_registration'] in (None,exclusion),'v3 exclusion drift')
    require(not s.has(RETIRED_MARKER),'shortfall already archived')
    s.put(CLEAR,sealed(dict(amendment=amendment_sha(s),v3=exclusion,baseline=digest,authorized=True)))
    # Move only the original marker. A later 200-task shortfall is terminal.
    os.rename(s.path(MARKER),s.path(RETIRED_MARKER))
    s.sync(s.path('expansion'));s.sync(s.path('state'))
    require_clearance(s)
    print('ACTIVE, source exclusions 440/440; no requests')

def require_clearance(s):
    require(s.has(CLEAR),'pending 440-task exclusion check; run offline activation',Amendment)
    x=check_sha(s.get(CLEAR),'activation')
    lock=check_sha(s.get(EXPANSION_LOCK),'expansion')
    # This clearance attests the original 80 rows, not subsequent budget-only revisions.
    require(x['amendment']==sha(s.raw(EXPANSION_LOCK)) and x['authorized'] is True and x['baseline']==lock['prior_evidence_sha']
        and s.raw(RETIRED_MARKER)==s.raw(ARCHIVE+'shortfall.json')
        and lock['v3_at_registration'] in (None,x['v3'])
        and x['v3']==compare_v3(lines(XP/'provenance_private.jsonl')),'activation evidence',Amendment)

def main():
    ap=Parser(allow_abbrev=False)
    ap.add_argument('action',choices=('register','activate','replay'))
    a=ap.parse_args()
    s=Store()
    with s.lock():
        if a.action=='register':register(s)
        elif a.action=='activate':activate(s)
        else:
            p,i=load_plan(s);e,digest=replay_boundary(s,p,i)
            require(digest==check_sha(s.get(EXPANSION_LOCK),'expansion')['prior_evidence_sha'],'replay drift')
            checkpoint(s)
            require(verify_old()==p['objects'],'origin drift')
            print('Replay OK',len(e.ledger.order),'attempts,',e.committed,'seats, next batch',screen_history(p['index'],p['slots'],e.snaps)[2])
if __name__=='__main__':sys.exit(command(main))
