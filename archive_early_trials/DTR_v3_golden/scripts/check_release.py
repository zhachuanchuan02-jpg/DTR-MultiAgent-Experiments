"""Verify the selected evidence and the gate definitions without writing to the source projects."""
from freeze import *
from solver_view import read_locked,plain
import bench,qa,screening_inventory
sys.path.insert(0,str(ROOT/'design'))
import schedule,probe_gate,ledger_demo,full_reserve_test
def validate_history(items):
 stats=review_history(items)
 base={q['id']:q for q in rows(AUDIT/'history_checked.jsonl')}
 orig={r['id']:r for r in rows(AUDIT/'history_type_checks.jsonl')}
 again={r['id']:r for r in rows(AUDIT/'history_recovery_checks.jsonl')}
 assert len(orig)==647 and len(again)==78
 for j,q in base.items():
  r=orig[j]
  assert r['job_sha']==job(q,'type') and r['checker_sha']==file_digest and r['decl_sha']==q['decl_sha']
  if q.get('type_hash'):correct(q,r,'type')
  else:assert not r['pass_check'] and j in again
 for q in rows(AUDIT/'history_recovered.jsonl'):correct(q,again[q['id']],'type')
 shadow=list(history_shadow.shadow())
 for q,r in zip(shadow,rows(AUDIT/'history_comparators.jsonl')):
  assert all(r[k]==v for k,v in q.items()) and r['job_sha']==job(q,'type') and set(r['statement_axioms'])<=AX
  assert not again[r['id']]['pass_check']
 assert len(shadow)==4
 return stats
def filemap():
 paths=[ROOT/'CURATED_POOL_PREVIEW.md',ROOT/'README.md',ROOT/'offline/verified_witnesses.jsonl',ROOT/'offline/README.md']
 for name in ('scripts','design','audit','data','solver','pool','lean_env','logs'):
  paths.extend(x for x in (ROOT/name).iterdir() if x.is_file() and not x.name.startswith('.'))
 result={}
 for p in sorted(paths):
  assert p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(ROOT)
  rel=str(p.relative_to(ROOT))
  assert '\n' not in rel and rel not in result
  result[rel]=file_sha(p)
 return result
def hashfile(save=False):
 f=ROOT/'SHA256SUMS';m=filemap()
 data=''.join(f'{v}  {k}\n' for k,v in m.items())
 if save:f.write_text(data)
 else:assert data==f.read_text(),'hash mismatch'
 print('SHA-256',len(m),'files',file_sha(f))
def verify_pool():
 targets=list(rows(AUDIT/'statements.jsonl'));ws=list(rows(OFFLINE/'verified_witnesses.jsonl'))
 assert len(targets)==len(ws)==416
 items=[]
 for q,w in zip(targets,ws):
  assert w['id']==q['id'] and w['proof_sha256']==sha(w['proof']) and set(w['axioms'])<=AX
  assert q['decl_sha']==sha(decl(q)) and q['alpha_sha']==sha(normal(q)) and q['skeleton_sha']==sha(normal(q,True))
  assert (3<=w['nonempty_body_lines']<=45 and w['key_tactics']==tactics(w['proof']))
  assert not re.search(r'\b(?:sorry|admit|sorryAx|native_decide)\b',w['proof'])
  items.append(dict(q,n=w['nonempty_body_lines'],proof=w['proof']))
 proofs={k:list(rows(AUDIT/(k+'.jsonl'))) for k in ['screens','proofs','decide','decide_kernel','static_B']}
 verify_all(items,proofs,ws)
 stat=validate_history(items)
 assert screening_inventory.summary()==json.loads((AUDIT/'screening_totals.json').read_text())
 prov=provenance.audit(items,False)
 neighbors,_=natural_check.compare(False,items)
 assert all(type(y['dice'])==float and y['dice']<1 for y in neighbors)
 meta=json.loads((AUDIT/'summary.json').read_text());byid={q['id']:q for q in items}
 assert meta['pool']==stats(items) and meta['history']==stat
 assert meta['external_model_calls']==meta['cost_cny']==0 and meta['local_only'] is True
 assert meta['natural_pairs']==len(neighbors)
 expected,close=tables(items,prov)
 lock=json.loads((POOL/'lock.json').read_text())
 assert lock['allow_paid'] is False and lock['status']=='AWAITING_HUMAN_REVIEW' and lock['seed']==SEED
 assert lock['counts']==SPLITS and lock['probe10']==CORE and lock['probe6']==BACKUP
 assert [tuple(x) for x in lock['similar_pairs_in_stage2']]==close
 assert set(lock['sha256'])=={'pool/manifest.csv'}|{'pool/'+n+'.jsonl' for n in SPLITS}|{'solver/'+n+'.jsonl' for n in NAMES}
 for rel,h in lock['sha256'].items():assert file_sha(ROOT/rel)==h,rel
 joined=[]
 for sp in SPLITS:
  ls=list(rows(POOL/(sp+'.jsonl')))
  assert ls==expected[sp] and [v['id'] for v in ls]==lock['group_ids'][sp] and len(ls)==SPLITS[sp]
  assert meta['splits'][sp]==stats([byid[q['id']] for q in ls])
  joined.extend(ls)
 assert list(csvrows(POOL/'manifest.csv'))==[{k:str(v) for k,v in x.items()}for x in joined]
 assert len({x['bare_sha256']for x in joined})==416
 assert set(p.name for p in SOLVER.iterdir())=={n+'.jsonl' for n in NAMES}
 for name,(sp,sl) in NAMES.items():
  inputs=read_locked(name)
  assert inputs==[bare(q) for q in expected[sp][sl]]
  for v in inputs:
   assert safe(v['binders']+' : '+v['goal']) and not re.search(r'\b(?:sorry|proof|admit|axiom|by|theorem|lemma|answer|tactic)\b|:=',line(v))
 for key in ('proof','proof_sha256','reference','id','witness_lines','key_tactics','source','difficulty','domain'):
  try:plain(dict(inputs[0],**{key:'bad'}))
  except ValueError:continue
  raise AssertionError(key)
 print('verified',len(items),'2 static paths, 3328 tactic failures, 832 decision failures, complete local proofs; four solver views clean')
 return meta
def review_design():
 out=schedule.build(True)
 a=json.loads((AUDIT/'probe_test.json').read_text());assert probe_gate.tests()==a
 assert a['required_micros']==a['conditional_cap_micros']*(a['max_requests']+a['retry_slots'])<=20_000_000
 assert full_reserve_test.test()==json.loads((AUDIT/'full_reserve_test.json').read_text())
 b=ledger_demo.tests()
 assert len(b['checks'])==18 and json.loads(json.dumps(b))==json.loads((AUDIT/'ledger_test.json').read_text())
 r=bench.plan(SPLITS['stage2_pool'],SPLITS['stage3_heldout'])
 assert r==json.loads((ROOT/'design/cost_and_time.json').read_text())
 for name,key in [('budget','budgets'),('probe','probe')]:
  v=list(csvrows(ROOT/'design'/(name+'.csv')))
  assert v==[{k:str(a) for k,a in row.items()} for row in r[key]]
 for b in r['budgets']:
  ct=8*320+(b['n']+b['repeats'])*12*b['arms']+80*80
  assert b['total_calls']==ct
  assert int(bench.D(b['hard_reserve_at_016'])*100)==2000+16*(ct+(ct+19)//20)
  assert int(bench.D(b['p90_plus_probe'])*100)==2000+63*ct//12 and ct*63%12==0
  assert int(bench.D(b['whole_416_reserve_10'])*100)==2000+10*(b['all_attempts']+202)
  assert bench.D(b['whole_416_reserve_10'])<=4691
 print('budget, queue, pilot and ledger tests OK')
def check_links():
 for d in [ROOT,*[ROOT/f for f in ('audit','data','design','lean_env','offline','logs')]]:
  for f in d.glob('*.md'):
   for x in re.findall(r'\]\(([^)]+)\)',f.read_text()):
    if x.startswith(('https://','http://','#')):continue
    assert (d/x.split('#')[0]).exists(),(f,x)
def main():
 assert __debug__
 verify_pool();review_design();qa.check()
 if '--audit' in sys.argv:return
 replay=(ROOT/'logs/replay.log').read_text().splitlines()
 assert replay[0]=='CLI: all 416 declarations and 4 port checks passed'
 assert replay[1]=='fixtures 9/9' and replay[-1]=='PASS 416 statements, proofs, 8 mandatory and 2 supplemental tactics per item'
 assert replay[2:-1]==['rechecked '+str(i)for i in range(50,401,50)]
 if '--seal' in sys.argv:hashfile(True)
 else:hashfile(False)
 check_links()
if __name__=='__main__':main()
