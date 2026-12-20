"""Read-only replay of the locked items in fresh Lean sessions. No solution model."""
from evidence import *
from verify import Worker
import subprocess
def cli(file):
 r=subprocess.run([str(LEAN/'runlean'),file],cwd=LEAN,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True,env={'PATH':'/usr/bin:/bin'})
 assert 'error:' not in r.stdout and 'sorry' not in r.stdout
 return r.stdout
def main():
 assert __debug__
 xs=list(rows(AUDIT/'statements.jsonl'));assert len(xs)==416
 ps={q['id']:q for q in rows(ROOT/'offline/verified_witnesses.jsonl')}
 assert len(ps)==416
 assert 'version 4.33.1' in (ROOT/'logs/lean_version.txt').read_text()
 assert (LEAN/'PoolStatic.lean').read_text()==static_source(xs)
 if '--quick' not in sys.argv:
  observed=cli('PoolStatic.lean')
  assert observed.splitlines()==(ROOT/'logs/PoolStatic.out').read_text().splitlines()
  assert cli('PortAudit.lean').count('Port_')==4
  print('CLI: all 416 declarations and 4 port checks passed',flush=True)
 w=Worker()
 try:
  w.start()
  assert file_sha(LEAN/'smoke.jsonl')==json.loads((AUDIT/'fixtures.json').read_text())['inputs']
  for i,r in enumerate(rows(LEAN/'smoke.jsonl')):
   x=w.run(r)
   assert passed(x,r['op'])==(i<2)
   if i==5:assert x['result']['error'].startswith('unapproved axioms')
   if i==8:assert x['tests']['simp']['ok']
  print('fixtures 9/9',flush=True)
  if '--quick' in sys.argv:
   ids={r['id'] for r in rows(ROOT/'pool/probe.jsonl')}
   xs=[x for x in xs if x['id'] in ids]
   assert len(xs)==16
  for n,q in enumerate(xs,1):
   z=ps[q['id']];p=z['proof']
   assert sha(p)==z['proof_sha256'] and proof_safe(p)
   for op,proof in [('screen',''),('proof','by\n  decide'),('proof','by\n  decide +kernel'),('proof',p)]:
    r=w.run(request(q,op,proof))
    assert r.get('ok') and all(r[k]==q[k] for k in TYPE) and set(r['statement_axioms'])<=AX,(q['id'],op)
    if op=='screen':
     assert passed(r,op),q['id']
    elif proof!=p:
     assert r['result']['kind']=='fail' and not r['result']['ok'] and r['result']['error']
    else:
     assert passed(r,op) and sorted(r['result']['axioms'])==sorted(z['axioms'])
   if n%50==0:print('rechecked',n,flush=True)
  print('PASS',len(xs),'statements, proofs, 8 mandatory and 2 supplemental tactics per item',flush=True)
 finally:w.close()
if __name__=='__main__':main()
