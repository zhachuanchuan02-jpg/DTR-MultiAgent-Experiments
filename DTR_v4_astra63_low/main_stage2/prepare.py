"""Offline only. Validate §1 before extracting or publishing anything."""
from common import *
from plan import *
from verifier import lean_version
from independent_design import verify_design

BASELINE = {
    "pool/SHA256SUMS": "ce6a230781ed103937408b819ec085d8f7340599ca866df2a63a0c747c28f31a",
    "pool/main_pool_120.jsonl": "d9c07bb4a6b037ea81506fa139489d7787f08277a4b5002637e35b030a8e1fd9",
    "pool/probe_20.jsonl": "325074b2a0a52b958d61e8fde70fa574e5c19f9d2c5aec609ed8a1fd9d7361d1",
    "pool/manifest.csv": "6587b30ff8fe69c8371fcf7725c2c249ddb68a4ff47e9abbecebc2c724a1e8a1",
    "audit/stage0.json": "7c01aa0447a1ddb7856310a8b404a65e4bbc526ae078e8aad4b0782fad1eac25",
    "audit/provenance_private.jsonl": "17ab0f256bfd421a82c346e921cee5293db7b506c7a6bdb322cffa7a92b47d2f",
    "lean_env/runlean": "24eb7d269099d3cbc33bcebd7467f3465dec1f7350d558839c563d54883d00b1",
    "lean_env/WorkerExact.lean": "760590e3ca6f0e8bae87eed180eb0e1e729e057ae8f2f0b2fbc59c2177c593ec",
    "host/stage.json": "fd6578345d7ad2d1ff696d0c9aab1a5431274fc803b91d3e84a54bbefd236189",
    "host/selection.json": "9214b22b0c592943d4d9cfcb5e9f289861295e7783c500dca86b14f1e3636a03",
    "PHASE1_PROBE_REPORT.md": "611a30f0982717ef79f05df8ea38e960750bae2f351ee8b4a1d598e2b4707e49",
    "audit/independent_certification.json": "8bfe33d3672a6d67bd6dc2fe83f3ca449cf6dda0c635a2e08f8e1e11bcf0b7c5"
}

def verify_old():
    require(fhash(ROOT/'STAGE2_PLAN_B_HANDOFF.md')==HANDOFF,'handoff drift')
    for name,digest in BASELINE.items():
        require(fhash(ROOT/name)==digest,'§1 byte drift '+name)
    for line in (ROOT/'pool/SHA256SUMS').read_text().splitlines():
        digest,name=line.split()
        require(name in ('probe_20.jsonl','main_pool_120.jsonl','manifest.csv') and
                fhash(ROOT/'pool'/name)==digest,'pool sums drift')
    return_map={}
    import json,hashlib,pathlib
    P=lambda p: ROOT/p
    def read(f):return json.loads((ROOT/f).read_bytes())
    def sha(x):return hashlib.sha256(x if isinstance(x,bytes) else json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False).encode()).hexdigest()
    stage=read('host/stage.json');cert=read('audit/independent_certification.json')
    require(cert['completed'] and cert['ok'] and cert['report_sha']==sha(P('PHASE1_PROBE_REPORT.md').read_bytes()),'§1 baseline mismatch')
    require(len(stage['scripts'])==8 and all(sha(P(s+'.py').read_bytes())==v for s,v in stage['scripts'].items()),'§1 baseline mismatch')
    calls={}
    for d in P('host/calls').iterdir():
     require(d.is_dir() and not d.is_symlink(),'§1 baseline mismatch')
     a=read(d/'request.json');b=read(d/'receipt.json')
     require(sha(a['identity'])==b['request_sha'] and a['started']==b['started'] and b['key']==a['identity']['key']==d.name and all(sha((d/f).read_bytes())==b[k] for f,k in [('events.jsonl','events_sha'),('stderr.txt','stderr_sha')]),'§1 baseline mismatch')
     calls[d.name]=b
    events=[]
    for ids,arms,turns in [([f'V4P{i:02}' for i in range(1,21)],['prefix'],[1,2]),(read('host/selection.json')['selected'],stage['arms'],[3,4,5])]:
     for q in ids:
      for arm in arms:
       for t in turns:
        e=read(f'host/rounds/{q}-{arm}-{t}.json')['events'];require([a['seat'] for a in e]==[1,2,3,4],'§1 baseline mismatch');events.extend(e)
    require(len(calls)==892 and len(events)==880,'§1 baseline mismatch')
    for key,o,digest in [('protocol_sha',stage,'90d40910c234c74651726e71083a541aa39e16185a08d6346df42b6d4b7d3a7d'),('calls_sha',calls,'6b7113c29c41ce8d73ace0d2f3639b75cc58b5572d2f1d7312fca593ee66ba38'),('events_sha',events,'4912d615ff704ccb7edb4b420d4ee022d9e69d488ec5da83078ec80f0736df1d')]:
     require(sha(o)==cert[key]==digest,'§1 baseline mismatch')
     return_map[key]=sha(o)
    return return_map

def code_hashes():
    files=[*BASE.glob('*.py'),*BASE.glob('tests/*.py'),BASE/'lean_env/WorkerExact.lean',
           BASE/'lean_env/runlean',BASE/'README.md',*XP.glob('*.py'),XP/'WorkerStatic.lean',XP/'selection.json']
    return {str(p.relative_to(BASE)):fhash(p) for p in sorted(files)}

def material(inputs,objects,lean):
    qs=pool_rows()
    p=dict(version=VERSION,hand_off_sha=HANDOFF,pool=POOL,index=schedule(qs,inputs['sources']),
        slots=allocation(),model=MODEL,effort='low',protocol_version=3,roles='pool row j=0..119, seat i=1..4, 1+((i-1+j//4+j%4)%4)',
        conventions='pair string 12..34, copy 1-based, domain code, primary/repeat, seat order sorted by H(arm/seat ...), repeat blocks slot ascending',
        arms=list(ARMS),argv=argv(),heartbeat=argv(True),limits=LIMITS,
        dispatch=dict(lanes=4,cap=16,lean_workers=4,stagger_ms=450,interval_s=600,credit=[32,120,16],
            checkpoint='pause on dispatch credit, drain, sample. 4 prefix questions max; <=120 suffix attempts',
            retries=3,cooldown=[15,30,60],reserve_pp=1,forecast_margin_pp=2,all_start_max=5,
            ramp=[16,12,8],previous_reset=PREVIOUS_RESET,timeout_s=[600,180]),
        inputs_sha=sha(inputs),origin_files=BASELINE,objects=objects,lean=lean,
        code=code_hashes(),statistics=stats_plan(),coverage=inputs['shield']['coverage'])
    verify_design(p,inputs)
    return p

def qualification(p):
    code=sha(p['code'])
    path='tests/qualification-'+code[:16]+'.json'
    s=Store()
    require(s.has(path),'run offline acceptance on this code before freezing')
    evidence=check_sha(s.get(path),'qualification')
    require(evidence['code_sha']==code and evidence['baseline']==p['objects'] and
        evidence['lean']==p['lean'] and evidence['workers']==4 and evidence['real_calls']==0 and
        evidence['synthetic']['differences']==0 and evidence['synthetic']['formal']==10904,
        'offline acceptance mismatch')
    return sha(evidence)

RECONNECT_LOCK='locks/A.reconnect-v1.json'
RECONNECT_PLAN='a07253d27d946ad2dba4c0cdc5f0783b489c5eb4426d4e9ef0c5e3d076757df2'
RECONNECT_FILES={'events.py','engine.py','quota.py','cost_audit.py','operations.py',
                 'prepare.py','audit_stage2.py','plot_stage2.py',
                 'tests/check_units.py','tests/check_full.py','tests/synthetic.py'}
TIMEOUT_LOCK='locks/A.lean-timeout-v1.json'
TIMEOUT_FILES={'verifier.py','engine.py','prepare.py','audit_stage2.py','plot_stage2.py',
               'tests/check_units.py','tests/check_failures.py'}
EXPANSION_LOCK='locks/A.expansion-v1.json'
EXPANSION_FILES={'common.py','prepare.py','plan.py','independent_design.py','engine.py','run_stage2.py','quota.py',
    'cost_audit.py','protocol.py','audit_stage2.py','replay.py','stats_a.py','stats_b.py','charts.py','plot_stage2.py',
    'README.md','expand_stage2.py','test_offline.py','tests/check_expansion.py','tests/check_units.py','tests/check_failures.py',
    'expansion/build.py','expansion/filters.py','expansion/scan.py','expansion/WorkerStatic.lean','expansion/selection.json'}
BUDGET_LOCK='locks/A.wave1-43-v1.json'
BUDGET_BEFORE='amendments/wave1-43-v1/before.json'
BUDGET_PARENT='474d3e5c9a7dff8a6191e6aa8bbee45a424244c528314d004b65ded72e0e9efe'
BUDGET_BEFORE_SHA='4019d8f96da3b0ce549d95eed8c5b8b9826f2d40ff8f9b7a1be17d28d4d2b0fe'
BUDGET_FILES={'README.md','common.py','quota.py','cost_audit.py','prepare.py','expand_stage2.py',
              'operations.py','charts.py','tests/check_expansion.py','tests/check_failures.py'}
SPLIT_LOCK='locks/A.wave2-split-v1.json'
SPLIT_BEFORE='amendments/wave2-split-v1/before.json'
SPLIT_PARENT='0ffac4e015c073850c45fa849e0d1a65c90691c12a8cf8807a0b414c7ae55fff'
SPLIT_BEFORE_SHA='ae0a5a7e1d9314a91d0fd23ed369fa685919c291d40e93d733989356bd818d59'
SPLIT_FILES={'common.py','quota.py','engine.py','run_stage2.py','prepare.py','cost_audit.py','operations.py',
             'audit_stage2.py','replay.py','tests/check_expansion.py','README.md'}
RUNTIME_LOCK='locks/A.runtime-macos274-v1.json'
RUNTIME_PARENT='eae1d8a42f285f0896d65fd2f701053e6b3db6142dee79fed00074a3ba7e48ff'
RUNTIME_FILES={'prepare.py','engine.py','cost_audit.py','tests/check_expansion.py'}
OLD_OS='macOS-27.3-arm64-arm-64bit'
NEW_OS='macOS-27.4-arm64-arm-64bit'
RUNTIME_FIRST=6
META_LOCK='locks/A.metadata-warning-v1.json'
META_PARENT='b1a4a52c1241b1a0dd92b73d50991ddd129b220a1051c55943cb2a41f6e2d9a0'
META_ARCHIVE='audit/recovery/metadata-warning-v1/'
META_MANIFEST='7c881e5e6a77488ba7c997a989ce7c6925b27be02a1b4de3f840d38c72387c78'
META_FILES={'events.py','cost_audit.py','prepare.py','tests/check_units.py','tests/check_expansion.py'}
META_KEY='heartbeat00093-a0'
META_RECEIPT='calls/'+META_KEY+'/receipt.json'
META_STOP='quota/stops/00006-1797696962058619000.json'
OLD98_LOCK='locks/A.wave2-old98-v1.json'
OLD98_PARENT='37cb50475ef40a049bc756e788fdf15d89eb7fc134c917941571fed1af7a8212'
OLD98_FILES={'common.py','README.md','prepare.py','run_stage2.py','cost_audit.py','operations.py','tests/check_expansion.py'}
OLD98_STOP='quota/stops/00007-1797702248788503000.json'
OLD98_STOP_SHA='0c5b7f5e74a9ea37f64c4a768ebd4bb1935d6c53cfa63444e4088961635b60b2'
EARLY_LOCK='locks/A.early-reset-1798321789-v1.json'
EARLY_PARENT='c073face04e1b007fc7d24d664500c71944f920222b769355be0364e88ce75a5'
EARLY_FILES={'prepare.py','engine.py','quota.py','cost_audit.py','tests/check_expansion.py'}
AMENDMENTS=((RECONNECT_LOCK,RECONNECT_FILES),(TIMEOUT_LOCK,TIMEOUT_FILES),(EXPANSION_LOCK,EXPANSION_FILES),
            (BUDGET_LOCK,BUDGET_FILES),(SPLIT_LOCK,SPLIT_FILES),(RUNTIME_LOCK,RUNTIME_FILES),(META_LOCK,META_FILES),(OLD98_LOCK,OLD98_FILES),
            (EARLY_LOCK,EARLY_FILES))

def budget_body(s,plan,code):
    """An additive revision only. Historical gate decisions and the prior baseline are immutable."""
    require(sha(s.raw(EXPANSION_LOCK))==BUDGET_PARENT and sha(s.raw(BUDGET_BEFORE))==BUDGET_BEFORE_SHA,
            'budget boundary manifest drift')
    before=check_sha(s.get(BUDGET_BEFORE),'budget boundary')
    old=before['code']
    require(plan_id(plan)==before['plan']==RECONNECT_PLAN and before['previous_sha']==BUDGET_PARENT and
            sha(old)==check_sha(s.get(EXPANSION_LOCK),'expansion')['code_sha'] and set(code)==set(old) and
            {k for k in code if code[k]!=old[k]}==BUDGET_FILES,'unauthorized quota source delta')
    for f in [before['prior_stop'],'expansion/activation.json','quota/samples/00001.json',
              'quota/samples/00033.json','state/segments/00004.json']:
        require(sha(s.raw(f))==before['files'][f],'prior budget evidence changed '+f)
    stop=check_sha(s.get(before['prior_stop']),'historical quota stop')
    last=check_sha(s.get('quota/samples/00033.json'),'historical quota sample')
    require(stop['code']==2 and stop['segment']==last['segment']==4 and stop['sample']==before['last_sample']==sha(last)
            and stop['reason']==last['stop']=='forecast plus 2 pp unavailable'
            and last['remaining']==4960 and last['baseline']['used_percent']==21 and last['sample']['used_percent']==33
            and last['sample']['resets_at']==last['baseline']['resets_at']==PREVIOUS_RESET
            and before['baseline_sha']==sha(last['baseline']) and last['committed']==before['formal']==960
            and stop['attempts']==before['attempts']==996,'budget boundary mismatch')
    require(plan['dispatch']['forecast_margin_pp']==2 and plan['dispatch']['reserve_pp']==1 and
            sha(plan['slots'])==before['slots_sha'] and sha(plan['statistics'])==before['statistics_sha'],
            'design or reserve changed')
    evidence=check_sha(s.get('tests/qualification-'+sha(code)[:16]+'.json'),'budget suite')
    from expand_stage2 import expansion_test
    require(evidence.get('network_allowed') is False and evidence.get('unclosed_workers')==0 and
            evidence['expansion']==expansion_test(s,code) and evidence['cases']>=43,'budget acceptance incomplete')
    return dict(plan=before['plan'],previous_sha=BUDGET_PARENT,prior_code=sha(old),code_sha=sha(code),
        changes={k:code[k] for k in BUDGET_FILES},qualification=qualification(dict(plan,code=code)),
        before_manifest=BUDGET_BEFORE_SHA,prior_evidence_sha=before['prior_evidence_sha'],
        activation_sha=before['activation_sha'],baseline_sha=before['baseline_sha'],origin_window=PREVIOUS_RESET,
        prior_stop=before['prior_stop'],prior_stop_sha=before['files'][before['prior_stop']],
        prior_segments=4,first_segment=5,prior_attempts=996,prior_committed=960,
        index_sha=before['original_index_sha'],slots_sha=before['slots_sha'],statistics_sha=before['statistics_sha'],
        prior_limits=EXPANSION_LIMITS,limits=WAVE1_LIMITS,forecast_margin_pp=2,reserve_pp=1,
        authorization='User approved Wave 1 +43 pp / 68% only. Retain full-wave forecast and 2 pp margin.',
        real_model_calls=0)

def split_body(s,plan,code):
    require(sha(s.raw(SPLIT_BEFORE))==SPLIT_BEFORE_SHA and sha(s.raw(BUDGET_LOCK))==SPLIT_PARENT,
            'split boundary drift')
    b=check_sha(s.get(SPLIT_BEFORE),'split boundary')
    for path,digest in b['files'].items():
        require(sha(s.raw(path))==digest,'wave1 evidence changed '+path)
    old=b['code']
    require(b['previous_sha']==SPLIT_PARENT and b['plan']==plan_id(plan)==RECONNECT_PLAN and
            sha(old)==check_sha(s.get(BUDGET_LOCK),'parent')['code_sha'] and old.keys()==code.keys() and
            {k for k in code if old[k]!=code[k]}==SPLIT_FILES,'split source delta')
    c=check_sha(s.get('locks/C.json'),'C')
    cert=check_sha(s.get('audit/wave1_certification.json'),'wave1 certificate')
    last=check_sha(s.get('quota/samples/00092.json'),'phase1-end')
    require(cert['ok'] and cert['scope']=='wave1' and cert['amendment_sha']==SPLIT_PARENT and
            cert['source_sha']==sha(old) and cert['evidence_sha']==b['prior_evidence_sha'] and
            cert['C']==b['C']==sha(c) and c['window']==PREVIOUS_RESET==1797896425 and
            c['sample_count']==92 and len(c['remaining'])==5760 and last['segment']==5 and
            last['reason']=='phase1-end' and last['committed']==cert['seats']==5584 and
            b['baseline_sha']==sha(last['baseline']) and b['slots_sha']==sha(plan['slots']) and
            b['statistics_sha']==sha(plan['statistics']),'split checkpoint drift')
    from expand_stage2 import expansion_test
    evidence=check_sha(s.get('tests/qualification-'+sha(code)[:16]+'.json'),'split suite')
    require(evidence['network_allowed'] is False and evidence['unclosed_workers']==0 and
            evidence['cases']>=45 and evidence['expansion']==expansion_test(s,code),'split acceptance')
    return dict(plan=b['plan'],previous_sha=SPLIT_PARENT,prior_code=sha(old),code_sha=sha(code),
        changes={k:code[k] for k in SPLIT_FILES},qualification=qualification(dict(plan,code=code)),
        before_manifest=SPLIT_BEFORE_SHA,baseline_sha=b['baseline_sha'],prior_evidence_sha=b['prior_evidence_sha'],
        prior_segments=5,first_segment=6,prior_committed=5584,prior_attempts=c['attempts'],C=b['C'],
        slots_sha=b['slots_sha'],statistics_sha=b['statistics_sha'],origin_window=PREVIOUS_RESET,
        prior_limits=WAVE1_LIMITS,limits=LIMITS,old_wave2=[90,90],old_full_forecast=False,
        forecast_margin_pp=2,reserve_pp=1,real_model_calls=0,
        authorization='User approved Wave 2 old-window partial run to 90% total only, then fresh-window resume +50 pp / 65% with full remaining forecast.')

def runtime_body(s,plan,code):
    require(sha(s.raw(SPLIT_LOCK))==RUNTIME_PARENT,'runtime parent drift')
    parent=check_sha(s.get(SPLIT_LOCK),'split')
    return dict(plan=plan_id(plan),previous_sha=RUNTIME_PARENT,prior_code=parent['code_sha'],
        changes={k:code[k] for k in RUNTIME_FILES},code_sha=sha(code),
        qualification=qualification(dict(plan,code=code)),real_model_calls=0,
        authorization='User approved macOS 27.3 to 27.4 only',prior_segments=5,
        first_segment=RUNTIME_FIRST,os_from=OLD_OS,os_to=NEW_OS)

def metadata_evidence(s):
    manifest=META_ARCHIVE+'before.json'
    require(sha(s.raw(manifest))==META_MANIFEST,'metadata manifest drift')
    b=check_sha(s.get(manifest),manifest)
    for f,h in b['files'].items():
        original=META_ARCHIVE+f+'.orig' if f==META_RECEIPT else f
        require(sha(s.raw(original))==h,'metadata evidence drift '+f)
    old=s.get(META_ARCHIVE+META_RECEIPT+'.orig')
    corrected=dict(old,ok=True,status='delivered',tool_count=0,tools=[],metadata_warnings=1)
    require(s.raw(META_RECEIPT)==(canonical(corrected)+'\n').encode(),'metadata receipt drift')
    return b

def metadata_body(s,plan,code):
    b=metadata_evidence(s)
    require(sha(s.raw(RUNTIME_LOCK))==META_PARENT and
            sha(b['code'])==check_sha(s.get(RUNTIME_LOCK),'runtime')['code_sha'] and
            all(sha(s.raw(META_ARCHIVE+k+'.orig'))==b['code'][k] for k in META_FILES),
            'metadata parent drift')
    return dict(plan=plan_id(plan),previous_sha=META_PARENT,prior_code=sha(b['code']),
        changes={k:code[k] for k in META_FILES},code_sha=sha(code),
        qualification=qualification(dict(plan,code=code)),real_model_calls=0,
        archive=META_ARCHIVE,before_manifest=META_MANIFEST,evidence=b['files'],
        stop=META_STOP,stop_sha=b['files'][META_STOP],segment=6,prior_attempts=5681,
        receipts={META_KEY:dict(before=b['files'][META_RECEIPT],after=sha(s.raw(META_RECEIPT)))},
        purpose='Exact pre-turn gpt-6.3-astra metadata warning. Count delivery and usage, no quota sample or admission.',
        authorization='User authorized offline reclassification of heartbeat00093-a0 and append-only metadata-warning-v1. No live calls.')

def old98_body(s,plan,code):
    require(sha(s.raw(META_LOCK))==OLD98_PARENT and sha(s.raw(OLD98_STOP))==OLD98_STOP_SHA
            and OLD_WAVE2==[98,98] and LIMITS['wave2']==[50,65] and plan['dispatch']['reserve_pp']==1,
            'old98 boundary drift')
    return dict(plan=plan_id(plan),previous_sha=OLD98_PARENT,prior_code=s.get(META_LOCK)['body']['code_sha'],
        changes={k:code[k] for k in OLD98_FILES},code_sha=sha(code),
        qualification=qualification(dict(plan,code=code)),real_model_calls=0,
        stop=OLD98_STOP,stop_sha=OLD98_STOP_SHA,first_segment=8,prior_old_wave2=[90,90],
        old_wave2=OLD_WAVE2,new_wave2=LIMITS['wave2'],reserve_pp=1,
        authorization='User authorized Wave 2 old-window prerun only at 98/98 after SIGINT, stop dispatch at 97%. Offline amendment only.')

def early_body(s,plan,code):
    from quota import EARLY_NEW_RESET,EARLY_SAMPLE_SHA
    sample='quota/samples/00127.json'
    stop='quota/stops/00008-1797717662318771000.json'
    a=check_sha(s.get(sample),sample);b=check_sha(s.get(stop),stop)
    require(sha(s.raw(OLD98_LOCK))==EARLY_PARENT and
            sha(s.raw(sample))=='a6da88d506db150ede40b8454f9f244e1b60dd15ea48fa95e295f991aed31678' and
            sha(s.raw(stop))=='ad61b9a04f1511c7714d8447e1ae5a36734c24225fba6da7a6ae257c0fd2dea3' and
            sha(a)==EARLY_SAMPLE_SHA==b['sample'] and a['stop']==b['reason']=='old window not verified' and
            a['baseline']==a['sample'] and a['sample']['resets_at']==EARLY_NEW_RESET and
            LIMITS['wave2']==[50,65] and plan['dispatch']['reserve_pp']==1,'early boundary drift')
    return dict(plan=plan_id(plan),previous_sha=EARLY_PARENT,prior_code=s.get(OLD98_LOCK)['body']['code_sha'],
        changes={k:code[k] for k in EARLY_FILES},code_sha=sha(code),qualification=qualification(dict(plan,code=code)),
        sample_00127_sha=sha(s.raw(sample)),stop_00008_sha=sha(s.raw(stop)),real_model_calls=0,
        origin_window=PREVIOUS_RESET,early_new_reset=EARLY_NEW_RESET,new_wave2=LIMITS['wave2'],reserve_pp=1,
        authorization='User approved Wave 2 resume only in observed early window 1798321789 from sample 00127 (0%), 1840 remaining, full startup forecast.')

def runtime_matches(plan,seq,baseline,current):
    first=plan.get('macos274_from_segment')
    if first is None:return canonical(current)==canonical(baseline)
    if baseline.get('os')!=OLD_OS:return False
    return canonical(current)==canonical(baseline) or (
        seq>=first and canonical(current)==canonical(dict(baseline,os=NEW_OS)))

def amendment_sha(s):
    # Each new head commits to the preceding sealed file, including its newline.
    return next((sha(s.raw(path)) for path,_ in reversed(AMENDMENTS) if s.has(path)),None)

def verified_code(s,plan):
    """Replay the qualified source deltas without changing any plan or request ID."""
    actual=code_hashes();expected=plan['code'];previous=None
    paths=set(s.files('locks/A.*.json'))
    require(paths=={path for path,_ in AMENDMENTS[:len(paths)]},'unknown or missing A amendment')
    for path,allowed in AMENDMENTS[:len(paths)]:
        patch=check_sha(s.get(path),path)
        require(not s.synthetic and patch['plan']==plan_id(plan)==RECONNECT_PLAN and
                patch.get('previous_sha')==previous and patch['prior_code']==sha(expected),
                'A amendment chain drift '+path)
        changes=patch['changes']
        require(set(changes)==allowed and all(expected.get(k)!=v and (k in expected or path==EXPANSION_LOCK) for k,v in changes.items()),
                'unexpected source delta '+path)
        expected={**expected,**changes}
        require(patch['code_sha']==sha(expected) and patch['qualification']==qualification(dict(plan,code=expected)),
                'A amendment qualification drift '+path)
        if path==BUDGET_LOCK:
            require(patch==budget_body(s,plan,expected),'budget amendment mismatch')
        if path==SPLIT_LOCK:
            require(patch==split_body(s,plan,expected),'split amendment mismatch')
        if path==RUNTIME_LOCK:
            require(s.raw(path)==(canonical(sealed(runtime_body(s,plan,expected)))+'\n').encode(),
                    'runtime amendment mismatch')
        if path==META_LOCK:
            require(s.raw(path)==(canonical(sealed(metadata_body(s,plan,expected)))+'\n').encode(),
                    'metadata amendment mismatch')
        if path==OLD98_LOCK:
            require(s.raw(path)==(canonical(sealed(old98_body(s,plan,expected)))+'\n').encode(),
                    'old98 amendment mismatch')
        if path==EARLY_LOCK:
            require(s.raw(path)==(canonical(sealed(early_body(s,plan,expected)))+'\n').encode(),
                    'early amendment mismatch')
        previous=sha(s.raw(path))
    require(actual==expected,'lock A source drift')
    return actual

def load_plan(store=None):
    s=store or Store()
    data=s.get('locks/A.json')
    plan=check_sha(data,'A')
    inputs=s.get('config/blind_index.json')
    require(plan['inputs_sha']==sha(inputs),'lock A input drift')
    verified_code(s,plan)
    require(plan['version']==VERSION and plan['pool']==POOL and plan['hand_off_sha']==HANDOFF==fhash(ROOT/'STAGE2_PLAN_B_HANDOFF.md'),'plan identity')
    require(plan['origin_files']==BASELINE and plan['limits']==(ORIGINAL_LIMITS if s.has(EXPANSION_LOCK) else LIMITS) and
        plan['argv']==argv() and plan['heartbeat']==argv(True) and plan['statistics']==stats_plan(),'frozen specification')
    for name in ('lean_env/runlean','lean_env/WorkerExact.lean','audit/stage0.json','pool/main_pool_120.jsonl'):
        require(fhash(ROOT/name)==BASELINE[name],'environment drift '+name)
    require(s.raw('locks/A.sha256')==(sha(s.raw('locks/A.json'))+'  A.json\n').encode(),'A file hash')
    verify_design(plan,inputs)
    if not s.synthetic:require(plan.get('offline_qualification')==qualification(plan),'offline evidence drift')
    if s.has(EXPANSION_LOCK):
        from expand_stage2 import validate_bound
        effective,combined=validate_bound(s,plan,inputs)
        require(s.has(BUDGET_LOCK),'missing accepted budget amendment')
        budget=check_sha(s.get(BUDGET_LOCK),'budget amendment')
        require(sha(effective['index'])==budget['index_sha'] and budget['limits']==WAVE1_LIMITS and s.has(SPLIT_LOCK) and
                effective['limits']==s.get(SPLIT_LOCK)['body']['limits'],
                'expanded index or effective limits drift')
        require(s.has(RUNTIME_LOCK),'missing runtime amendment')
        return dict(effective,wave1_budget_from_segment=budget['first_segment'],
                    old98_from_segment=8,macos274_from_segment=RUNTIME_FIRST),combined
    return plan,inputs

def freeze(s):
    old=verify_old()
    inputs=prepare_inputs()
    p=material(inputs,old,'synthetic fixture only' if s.synthetic else lean_version())
    if not s.synthetic:p['offline_qualification']=qualification(p)
    for path in s.files('locks/*'):
        require(path in ('locks/A.sha256','locks/A.json',RECONNECT_LOCK,TIMEOUT_LOCK,EXPANSION_LOCK,BUDGET_LOCK,SPLIT_LOCK,RUNTIME_LOCK,META_LOCK,'locks/B.json','locks/B_enrollment.json','locks/C.json'),'conflicting registration '+path,Amendment)
    if s.has('locks/A.json'):
        if s.has(EXPANSION_LOCK):
            effective,registered=load_plan(s)
            original=check_sha(s.get('locks/A.json'),'A')
            require(inputs==s.get('config/blind_index.json') and p==dict(original,limits=LIMITS,code=code_hashes(),
                    offline_qualification=p['offline_qualification']),'expanded registration drift',Amendment)
            return effective
        if s.has(RECONNECT_LOCK):
            original,registered=load_plan(s)
            require(inputs==registered and p==dict(original,code=code_hashes(),offline_qualification=p['offline_qualification']),
                    'amended preregistration differs',Amendment)
            return original
        require(s.get('locks/A.json')==sealed(p),'existing preregistration differs',Amendment)
        require(s.has('config/blind_index.json') and s.get('config/blind_index.json')==inputs,'missing input seal')
    else:
        require(not any(s.files(x+'/**/*') for x in ('calls','rounds','frozen','quota','state','locks')),'state without plan',Amendment)
    s.put('config/blind_index.json',inputs)
    s.put('locks/A.json',sealed(p))
    s.write('locks/A.sha256',sha(s.raw('locks/A.json'))+'  A.json\n')
    require(load_plan(s)==(p,inputs),'plan round trip')
    return p

def main():
    parser=Parser(description='Offline, immutable plan A')
    parser.add_argument('--freeze-plan',action='store_true',required=True)
    parser.parse_args()
    s=Store()
    with s.lock():
        p=freeze(s)
        print('A object',plan_id(p),'file',sha(s.raw('locks/A.json')))
        print(len(p['index']),'indexed, 72 slots, 36+36, repeat slots',[x['slot'] for x in p['slots'] if x['repeat']])
        print('No dispatch. No B/C or budget initialized.')

if __name__=='__main__':sys.exit(command(main))
