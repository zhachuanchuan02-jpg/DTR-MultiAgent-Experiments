"""Verify the public sample text, the accounting tables and local toolchain evidence."""
from common import *
from decimal import Decimal as D, ROUND_HALF_UP
from provenance import MATHLIB
import subprocess
def runtime():
 tc=Path('/Users/chen/.elan/toolchains/leanprover--lean4---v4.33.1')
 ml=V2/'lean_env/mathlib'
 logs=ROOT/'logs'
 ver=(logs/'lean_version.txt').read_text().strip()
 assert ver==subprocess.check_output([str(LEAN/'runlean'),'--version'],cwd=ROOT,text=True,env={'PATH':'/usr/bin:/bin'}).strip()
 assert 'version 4.33.1' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver
 hashes={'Lean binary':file_sha(tc/'bin/lean'),'Mathlib.lean':file_sha(ml/'Mathlib.lean'),
   'Mathlib.olean':file_sha(ml/'.lake/build/lib/lean/Mathlib.olean'),'Mathlib toolchain':file_sha(ml/'lean-toolchain')}
 assert file_sha(LEAN/'lean-toolchain')==hashes['Mathlib toolchain']
 recorded=json.loads((AUDIT/'history_inputs.json').read_text())['hashes']
 assert all(file_sha(V2/f)==v for f,v in recorded.items())
 return dict(cli=ver,mathlib_revision_from_v2=MATHLIB,local_fingerprints=hashes,
   note='Top-level library files, not an attestation of each transitive module.',raw_inputs_changed=False,
   mathlib_path='../DTR_v2_lean_step5/lean_env/mathlib',approval='pending',paid_calls=0)
def docs():
 preview=(ROOT/'CURATED_POOL_PREVIEW.md').read_text()
 design=(ROOT/'design/CONCURRENCY_AND_BUDGET.md').read_text()
 p=list(rows(POOL/'probe.jsonl'))
 assert len(p)==16==len(re.findall(r'\*\*P[0-9][0-9] ·',preview))
 for q in p:
  code='首测' if q['position']<=10 else '备用'
  regex=r'\*\*P%02d · %s · %s（([^）]+)）· %d 行\*\*  \n[^\n]+  \n`([^\n]+)`'%(q['position'],code,q['id'],q['witness_lines'])
  m=re.search(regex,preview)
  assert m and m[2]==q['goal'] and (m[1]==q['subset'] if q['subset'] else m[1].startswith('miniF2F Valid')),q['id']
 assert set(re.findall(r'(?<!\w)[FM]\d{3,4}(?!\w)',preview))=={q['id'] for q in p}
 for name in ['manifest.csv','lock.json']:assert file_sha(POOL/name) in preview
 lines=preview.splitlines();details=design.splitlines()
 for row in csvrows(ROOT/'design/budget.csv'):
  k=row['tier']
  r=next(s for s in lines if s.startswith('| '+k+' | '))
  amounts=[f'{D(row[col]):,.2f}' for col in ('mean_plus_probe','p90_plus_probe','full_prefix_p90_plus_probe','hard_reserve_at_016','balance_after_reserve')]
  assert [x.strip()for x in r.split('|')[3:-1]]==amounts
  assert any(all(num in s for num in amounts) for s in details)
  assert any(s.startswith('| '+k+' | ') and all(f"{int(row[x]):,}" in s for x in ('main_calls','repeat_calls','heldout_calls','prefix_calls','total_calls','plan_attempts')) for s in details)
  if k=='C':
   assert all(f'{D(row[col]):,.2f}' in preview for col in ('whole_416_reserve_10','whole_416_reserve_16','whole_416_topup_16'))
   assert f"{(int(row['total_calls'])-int(row['heldout_calls']))//4:,} 个同步轮次" in design
 cost=json.loads((ROOT/'design/cost_and_time.json').read_text())
 for k in ['A','B','C']:
  h=cost['main_hours'][k]
  h2=lambda x:str(D(str(x)).quantize(D('.01'),rounding=ROUND_HALF_UP))+' h'
  numbers=[h2(h['v2'][l]['mean']) for l in ('1','3','4')]+[h2(h[mode]['4']['p90']) for mode in ('v2','stress')]
  assert any(s.startswith('| '+k+' | ') and all(x in s for x in numbers) for s in details)
 summary=json.loads((AUDIT/'summary.json').read_text())
 for d in DOMAINS:
  dist=summary['by_domain'][d]['difficulty'];assert '| '+LABEL[d]+' | '+' | '.join(str(dist.get(k,0)) for k in ('B','B+','B++','C'))+' |' in preview
 assert all(str(n)+' 道' in preview for n in summary['pool']['line_bins'].values())
 assert '0 元' in preview
 return dict(preview_items=16,excerpt_matches=16,reviewed_tier_rows=3,no_heldout_ID_in_preview=True,linked_hashes=2)
def check(save=False):
 row=runtime();checks=docs()
 for file,t in [('runtime.json',row),('preview_test.json',checks)]:
  if save:dump(AUDIT/file,t)
  else:assert t==json.loads((AUDIT/file).read_text())
 assert file_sha(LEAN/'smoke.jsonl')==json.loads((AUDIT/'fixtures.json').read_text())['inputs']
 assert file_sha(ROOT/'logs/smoke.out')==json.loads((AUDIT/'fixtures.json').read_text())['log']
 print('toolchain and preview QA',checks)
if __name__=='__main__':check('--save' in sys.argv)
