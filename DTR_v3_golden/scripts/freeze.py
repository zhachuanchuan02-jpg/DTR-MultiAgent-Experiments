"""Package statements and verification receipts. Never directs calls at a model."""
from cohorts import *
from evidence import *
from review import eligible,proved,rejects
from lookalikes import pairs
import provenance,history_shadow,natural_check

OFFLINE=ROOT/'offline'
def review_history(items,recheck_sources=True):
 inputs=json.loads((AUDIT/'history_inputs.json').read_text())
 if recheck_sources:
  for f,d in inputs['hashes'].items():
   assert file_sha(V2/f)==d,f
 h0=list(rows(AUDIT/'history_all.jsonl'));h=list(rows(AUDIT/'history_checked.jsonl'))
 orig={q['id']:q for q in h0};old={q['id']:q for q in h}
 locked={q['id']:q for q in csvrows(AUDIT/'history_187.csv')}
 assert len(h0)==len(orig)==len(old)==len(h)==647 and len(locked)==187
 assert {q['id'] for q in h if q['in_manifest']}==set(locked)
 for j,v in old.items():
  a=orig[j]
  for k in KEYS:
   if a.get(k):assert a[k]==v[k]
  if j in locked:
   assert all(locked[j][k] and locked[j][k]==v[k] for k in ['id','src_name','raw_sha','decl_sha','alpha_sha','skeleton_sha','type_hash'])
   assert v['type_alpha'] and v['type_shape']
 extra=list(rows(AUDIT/'history_recovered.jsonl'));proxies=list(rows(AUDIT/'history_comparators.jsonl'))
 assert all(r['mode']=='comparison_only' and r['parent_decl_sha']==old[r['id']]['decl_sha'] for r in proxies)
 t={j for j,v in old.items() if v.get('type_hash')};u={r['id'] for r in extra};v={r['id'] for r in proxies}
 assert (len(t),len(u),len(v))==(569,74,4) and len(t|u|v)==647
 used=bank(h+extra+proxies);seen=bank([])
 for q in items:
  assert all(q[k] for k in KEYS)
  assert not collision(used,q) and not collision(seen,q),(q['id'],collision(used,q),collision(seen,q))
  register(seen,q)
 return dict(manifests=len(locked),history_ids=len(old),manifest_four_keys=187,screen_log_rows=inputs['log_rows'],original_types=len(t),
             extra_types=len(u),total_historical_types=len(t|u),comparison_only=sorted(v),
             exclusions_checked=list(KEYS),manifest_hits=0,extended_hits=0,proxy_hits=0,internal_hits=0)
def stats(xs):
 bands=[(3,3),(4,15),(16,20),(21,26),(27,45)]
 val=lambda k:dict(collections.Counter(q[k] for q in xs))
 return dict(n=len(xs),domain=val('domain'),source=val('source'),subset=dict(collections.Counter(q['subset'] or 'miniF2F-Valid' for q in xs)),difficulty=dict(collections.Counter(bucket(q['n']) for q in xs)),
  lines=rank_summary([q['n'] for q in xs]),line_bins={str(l) if l==r else str(l)+'-'+str(r):sum(l<=q['n']<=r for q in xs) for l,r in bands},
  kernel_decision_used=sum('decide +kernel' in q['proof'] for q in xs),
  statements_with_Finset=sum('Finset' in full(q) for q in xs),
  excluded_symbols=sum(bool(re.search('padicValNat|[Tt]otient',full(q))) for q in xs))
def export():
 # A committed cohort cannot be overwritten by rerunning the construction entry point.
 if (POOL/'lock.json').exists():
  record=json.loads((POOL/'lock.json').read_text())
  assert record['seed']==SEED and record['counts']==SPLITS and not record['allow_paid']
  for path,h in record['sha256'].items():
   assert (ROOT/path).is_relative_to(ROOT) and file_sha(ROOT/path)==h,path
  print('Already locked. No files changed. Use scripts/check_release.py for validation.')
  return
 selected=list(rows(WORK/'selected.jsonl'));proof_input=list(rows(WORK/'proof_final.jsonl'))
 e=eligible();xs=[e[k] for k in sorted(e)]
 assert len(xs)==len(selected)==len(proof_input)==416
 for x,y,z in zip(xs,selected,proof_input):
  assert all(x[k]==v for k,v in y.items()) and z==dict(y,proof=x['proof'])
  assert 'proof' not in y
 history_shadow.check(False)
 hstats=review_history(xs)
 prov=provenance.audit(xs,False)
 nh,_=natural_check.compare(True,selected)
 assert not any(isinstance(r['dice'],str) or r['dice']==1 for r in nh)
 checks=pull(xs);ws=witnesses(xs,checks['proofs'])
 verify_all(xs,checks,ws)
 for k,v in checks.items():write_rows(AUDIT/(k+'.jsonl'),v)
 write_rows(OFFLINE/'verified_witnesses.jsonl',ws)
 write_rows(AUDIT/'history_type_checks.jsonl',(r for r in rows(WORK/'screen.jsonl') if r['op']=='type'))
 # Full audit details are excluded from solver views.
 write_rows(AUDIT/'statements.jsonl',selected)
 rejected=[]
 for j,q in sorted(proved().items()):
  if j not in e:
   reason=rejects().get(j,'body_outside_3_45')
   assert reason!='body_outside_3_45' or q['n']<3 or q['n']>45
   rejected.append(dict(id=j,source=q['source'],domain=q['domain'],n=q['n'],reason=reason))
 write_csv(AUDIT/'manual_exclusions.csv',rejected)
 related=pairs()
 write_csv(AUDIT/'similarity_review.csv',related,['id','other','history','kind','dice','coverage','align'])
 table=emit(xs,prov)
 refs={k:stats([e[q['id']] for q in seq]) for k,seq in table.items()}
 overview=dict(local_only=True,external_model_calls=0,cost_cny=0,available_sources=['FormalMATH-All','miniF2F-Valid'],
       unavailable_offline=['internlm/Lean-Workbook','miniF2F-Test'],confirmed_drafts=len(xs)+len(rejected),extra_exclusions=dict(collections.Counter(z['reason'] for z in rejected)),
       natural_pairs=len(nh),normalized_text_hits=0,number_free_text_hits=0,similar_pairs_flagged=len(related),similar_vs_old=sum(r['history'] for r in related),history=hstats,pool=stats(xs),splits=refs,
       by_domain={d:stats([q for q in xs if q['domain']==d]) for d in DOMAINS},verified=dict(static_A=len(xs),static_B=len(xs),exact_type_agreements=len(xs),independent_proofs=len(ws),
       mandatory_single_failures=len(xs)*len(TACTICS),supplementary_decide_failures=len(xs)*2,unresolved_or_timeout=0,unapproved_axioms=0,placeholders=0,
       proof_wall_s=rank_summary([r['seconds'] for r in checks['proofs']]),axiom_union=sorted(set(a for w in ws for a in w['axioms']))))
 dump(AUDIT/'summary.json',overview)
 print('frozen',overview['pool'])
 print('manifest',file_sha(POOL/'manifest.csv'))
 print('lock',file_sha(POOL/'lock.json'))
if __name__=='__main__':export()
