"""Verify Gate 1 records without performing any online action.
This file checks consistency, not statistical readiness for the next gate.
"""
from pathlib import Path
import sys,json,hashlib,csv,collections,re
R=Path(__file__).resolve().parents[1]
def rd(p):return json.loads((R/p).read_text())
def a(name):return rd('analysis/'+name+'.json')
def h(p):return hashlib.sha256((R/p).read_bytes()).hexdigest()
def csvs(name):return list(csv.DictReader((R/('analysis/'+name+'.csv')).open()))
def audit():
    if not __debug__:raise RuntimeError('do not disable assertions')
    lock=rd('GATE1_CLOSED')
    assert lock['closed'] and lock['authorized_next_stages']==[] and lock['receipts']==444
    source=a('source_check');normal=a('inputs_audit');second=a('second_counts')
    full=a('Gate1Audit');ctrl=a('controls');caps=a('cap_review');cash=a('account')
    receipts=a('receipts_audit')
    assert normal['requests']==420 and normal['origins']==14 and normal['runs']==35 and normal['verified']
    assert caps['received']==24 and caps['controls']==36 and caps['verified']
    assert source['selected']==100 and source['source_match_count']==100 and source['held_out_sent']==0
    assert len(rd('data/held_out.json'))==86 and len(rd('data/calibration.json'))==14 and len(rd('data/inspection.json'))==3
    assert len(list((R/'data/snapshots').glob('*.json')))==14
    assert receipts['final'] and receipts['paired_meter_checks']==receipts['completed_waves']
    assert source['request_count']==receipts['success']==second['calls']==cash['call_count']==444
    assert receipts['tries']==cash['attempts_delta'] and receipts['tries']-444==cash['failed_delta']
    assert cash['highwater_delta']+.55*(444-cash['posted_through'])<35 and cash['total_with_tail']<35
    assert all(v==0 for v in cash['count_discrepancy'].values()) and second['all_checks']
    assert abs(sum(float(r['amount_cny']) for r in csvs('cost_by_arm'))-cash['total_with_tail'])<.0001
    f=rd('logs/fixtures.json');fx=rd('logs/fixtures_exact.json')
    assert len(f)==41 and sum(r['actual'] for r in f)==10 and all(r['actual']==r['expected'] for r in f)
    assert fx['base_fixtures']==41 and fx['ok'] and not fx['hidden']
    p=a('rejudge_prefix');s=a('rejudge_suffix')
    for z in (p,s):
        assert not z['different_verdicts'] and not z['different_semantic_edges'] and z['engine_sha']==h('lean_env/WorkerExact.lean')
        assert not any(y['online'] or not y['recomputed'] for y in z['visibility'])
    assert all(v['id'] not in rd('data/inspection.json') for v in p['visibility'])
    assert s['altered_publicity']==0 and p['accepted']+s['accepted']==normal['claims']
    assert a('Gate1Prefix')['ok'] and a('Gate1Prefix')['verified']==p['accepted']
    assert full['expected']==second['keys']==full['verified']==full['hash_matched']==sum(full['counts'].values())
    assert full['ok'] and not full['illegal_axioms'] and not full['sorry'] and full['errors']==0
    assert full['source_sha']==h('lean_env/Gate1Audit.lean') and full['log_sha']==h('logs/Gate1Audit.log')
    assert len({r['name'] for r in full['items']})==full['expected']
    assert all(r['match'] and set(r['rechecked_axioms'])<={'propext','Classical.choice','Quot.sound'} for r in full['items'])
    assert {y['id'] for y in ctrl['origin_checks']}==set(rd('data/inspection.json')) and ctrl['n']==21
    assert all(len({y['sha'] for y in ctrl['origin_checks'] if y['id']==q})==1 for q in rd('data/inspection.json'))
    assert ctrl['matched']['placebo']['input4']==ctrl['matched']['off_splice']['input4']==12
    assert ctrl['initial']['k2_keep']['same_prompt']==12 and ctrl['initial']['k2_reset']['same_prompt']==ctrl['initial']['k4']['same_prompt']==0
    assert len(csvs('cap_responses'))==60 and len(csvs('calls'))==444 and len(csvs('cost_by_arm'))==41
    assert a('amount_check')['independently_aligned']==cash['fit_windows'] and a('gate1_algebra')['checked']
    assert len(csvs('facts'))+sum(z['wins'] for z in a('metrics'))==normal['claims']
    assert len(csvs('public_channel'))==420 and a('public_channel')['off']['current_cards']==0
    assert not any(x['new_equation']=='1' and x['arm'].startswith('off') for x in csvs('tip_case'))
    peers=a('printed_dependencies')
    assert peers['ok'] and peers['source']==h('lean_env/Gate1Peer.lean') and peers['log']==h('logs/Gate1Peer.log')
    assert len(peers['links'])==sum(r['peer']=='1' and r['direct']=='1' for r in csvs('proof_dependencies'))
    assert all(r['printed_reference'] for r in peers['links'])
    assert a('overlap')['verified'] and a('overlap')['n']==6
    assert a('sanity_only')['ok'] and not a('sanity_only')['include_in_recovery'] and len(a('sanity_filtered')['checked'])==3
    for f,src in [('sanity_only','Gate1SanityOnly'),('overlap','Gate1Overlap'),('tip_case','Gate1TipControl')]:
        z=a(f)
        assert z['log_sha']==h('logs/'+src+'.log') and z.get('lean_sha',z['source_sha'] if 'source_sha' in z else None)==h('lean_env/'+src+'.lean')
    assert a('dashboard')['prefix']['solved']==second['solved']==11 and len(a('invariants'))==3
    assert a('budget_plan')['reference']['pre_approved']==0 and not any(int(r['pre_approved']) for r in csvs('planning_only'))
    report=dict(offline_consistency=True,authorization='Gate 1 only; closed',paid_responses=444,held_out_calls=0,
                rechecked_experimental_claims=full['verified'],hash_match_count=full['hash_matched'],
                diagnostic_claims_excluded=True,no_stage2=True,no_stage3=True,unposted_responses=cash["call_count"]-cash["posted_through"])
    (R/'analysis/gate_checks.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report)
if __name__=='__main__':audit()
