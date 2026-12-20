"""Read-only handoff check by default. Index the gate exactly once with --seal."""
import hashlib,json,re,sys,csv
from pathlib import Path
from decimal import Decimal as D
from collections import Counter
R=Path(__file__).resolve().parents[1]
P=R.parent
def file(f):return (R/f).read_bytes()
def js(f):return json.loads(file(f))
def report(f):return js('analysis/'+f+'.json')
def sha(f):return hashlib.sha256(file(f)).hexdigest()
def verify():
    assert __debug__ and js('../GATE1_CLOSED')['closed']
    lock=js('../GATE1_5_CLOSED')
    assert lock['closed'] and lock['dispatch']=='disabled' and not lock['authorized_next_stages']
    assert lock['complete_runs']==32 and lock['responses']==384 and not lock['main']
    assert sha('../GATE1_CLOSED')==sha('history/GATE1_CLOSED')
    assert sha('history/SHA256SUMS')=='7e1286c81b9327ed4183289772807999dec46b875058079329e5e579b4eb31c8'
    for entry in file('history/SHA256SUMS').decode().splitlines():
        exp,f=entry.split('  ',1)
        assert sha(('history/' if f=='PROGRESS.md' else '../')+f)==exp
    plan=js('data/gate15_plan.json')
    expected=hashlib.sha256(json.dumps(plan,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    assert expected==lock['plan_sha']==file('data/gate15_plan.sha256').decode().strip()
    for f,h in plan['hashes'].items():assert sha(f)==h
    paths=list((R/'logs/runs').glob('*/*.json'))
    assert len(paths)==32
    mapping={str(p.relative_to(R/'logs')):sha(p) for p in paths}
    assert hashlib.sha256(json.dumps(mapping,sort_keys=True,separators=(',',':')).encode()).hexdigest()==lock['run_hash']
    sel=js('data/inspection.json')
    assert sel==lock['inspection']==report('second_counts')['unsolved']==['F0013','M159','F0137','F2634']
    check=report('closed_check')
    assert check['locked'] and check['blocked_entrypoints']==3 and check['gate1_original_unchanged'] and check['billing_unchanged']
    assert len(report('invariants'))==4
    assert report('preflight')['ok'] and report('source_witness')['ok'] and not report('source_witness')['model_outcome']
    static=report('static_second');assert static['static']==8 and len(static['checks_per_problem'])==8 and static['error_lines']==0
    src=report('source_recheck')
    assert src['locked_inputs'] and src['source_match_count']==8 and src['partitions_disjoint'] and not src['held_out_sent']
    assert set(report('source_check')['distinct'].values())=={108}
    assert len(js('logs/fixtures.json'))==41 and all(x['actual']==x['expected'] for x in js('logs/fixtures.json'))
    assert report('inputs_audit')['verified'] and report('inputs_audit')['requests']==src['request_count']==384
    out=report('summary');money=report('account');ind=report('second_counts')
    assert ind['consistent'] and ind['responses']==money['call_count']==384 and all(v==0 for v in money['count_discrepancy'].values())
    assert report('receipts_audit')['final'] and report('receipts_audit')['as_of']==money['last_utc']
    assert D(str(money['project_reserved']))<=35 and D(str(money['highwater_including_carry']))<D('18.5')
    assert D(str(money['project_reserved']))-D('11.6113')<=20
    assert not out['future_stages_authorized'] and not report('planning')['approved'] and not report('quota_check')['selected_main_items']
    assert out['prefix']['runs']==8 and out['suffix']['runs']==24
    assert all(t['runs']==4 for t in out['by_arm'].values())
    assert set(out['by_arm'])==set(plan['arms'])
    assert sum(t['solved'] for t in out['by_arm'].values())==out['suffix']['solved']
    assert all(v['ok'] for v in map(report,['semantic_lean','quick_recheck','Gate15Audit','trace_audit']))
    assert report('link_check')['checked'] and report('link_check')['tables']==28 and report('link_check')['overall']==out['vlr']
    assert report('signal')['calls']==384 and report('no_splice')['request4']==16
    for name,fn in [('Gate15Audit','Gate15Audit'),('Gate15Prefix','Gate15Prefix'),('semantic_lean','Gate15Semantics'),('quick_recheck','Gate15Simple'),('source_witness','SourceWitness')]:
        z=report(name)
        assert z['source_sha']==sha('lean_env/'+fn+'.lean') and z['log_sha']==sha('logs/'+fn+'.log')
    a=report('Gate15Audit')
    assert a['verified']==a['expected']==a['hash_matched']==ind['verified_claims']
    assert not a['illegal_axioms'] and not a['sorry'] and not a['errors']
    for s in ('prefix','suffix'):
        b=report('rejudge_'+s)
        assert b['accepted']==out[s]['lemmas']+out[s]['full']
        assert not any(b[k] for k in ['different_verdicts','altered_publicity','different_semantic_edges'])
    scan=report('private_scan')
    assert not scan['active_secret_matches'] and not scan['credential_patterns_in_reports_logs']
    for name in ('GATE1_5_BRIEF.md','PROGRESS.md'):
        text=(P/name).read_text()
        amounts=[f"{money[k]:.4f}" for k in ('highwater_delta','total_with_tail','project_with_tail')]
        assert all(v in text for v in ['Stage 2','GATE1_5_CLOSED','384','4/8','VLR',*amounts]),name
        assert all(v not in text for v in ('TODO','TBD','PLACEHOLDER','{{','}}}'))
    brief=(P/'GATE1_5_BRIEF.md').read_text()
    for k in ('pre','post','all'):
        fees=report('planning')['fee'][k]
        assert all(f"{fees[t]:.4f}" in brief for t in ('p90','mean','median')), k
    print('verified',len(paths),'runs',ind['responses'],'replies',a['verified'],'accepted proofs and lemmas')
def index():
    roots=[P/n for n in ('GATE1_5_BRIEF.md','PROGRESS.md','GATE1_5_CLOSED')]
    files=sorted(roots+[p for p in R.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts])
    assert not any(p.name.endswith('.tmp') for p in files)
    links=0
    for f in files:
        if f.suffix!='.md':continue
        for url in re.findall(r'\]\(([^)\n]+)\)',f.read_text()):
            if url.startswith(('https://','http://','#','mailto:')):continue
            base=P if f.parent==R/'history' else f.parent
            assert (base/url.split('#')[0]).resolve().exists(),(f.name,url)
            links+=1
    manifest=P/'GATE1_5_SHA256SUMS'
    digest=''.join(sha(p)+'  '+str(p.relative_to(P))+'\n' for p in files)
    if '--seal' in sys.argv and not manifest.exists():
        with manifest.open('x') as f:f.write(digest)
    assert digest==manifest.read_text()
    print(len(files),'indexed files',links,'local links',sha(manifest))
if __name__=='__main__':
    verify()
    index()
