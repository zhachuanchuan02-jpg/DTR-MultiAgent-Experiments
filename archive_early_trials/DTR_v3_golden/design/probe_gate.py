"""Offline gate definition. Tests run on synthetic status flags only.
An accepted pilot can never authorize a request or advance to the main stage by itself.
"""
from pathlib import Path
from math import floor
import json,csv,hashlib
ROOT=Path(__file__).resolve().parents[1]
LOCK=ROOT/'pool/lock.json'
def assess(rows,spent_micros,nonfinal=0):
 lock=json.loads(LOCK.read_text())
 ids=lock['probe10']
 if type(spent_micros)!=int or spent_micros<0 or spent_micros>20_000_000 or nonfinal:
  return dict(valid=False,reason='ledger',allow_paid=False)
 if [r.get('id') for r in rows]!=ids:
  return dict(valid=False,reason='missing or extra ID / wrong order',allow_paid=False)
 for r in rows:
  if r.get('checks_ok') is not True or type(r.get('prefix_solved'))!=bool:
   return dict(valid=False,reason='incomplete prefix',allow_paid=False)
  solved=r['prefix_solved']
  for k in ('on0','on4'):
   if (solved and r.get(k) is not None) or (not solved and type(r.get(k))!=bool):
    return dict(valid=False,reason='branch completion',allow_paid=False)
 u=[r for r in rows if not r['prefix_solved']]
 m=len(u);dead=sum(not (r['on0'] or r['on4']) for r in u)
 diff=sum(r['on0']!=r['on4'] for r in u)
 byid={r['id']:r['domain'] for r in csv.DictReader((ROOT/'pool/manifest.csv').open()) if r['split']=='probe'}
 counts={d:sum(byid[r['id']]==d for r in u) for d in sorted(set(byid.values()))}
 return dict(valid=True,n=len(rows),prefix_solved=len(rows)-m,eligible=m,eligible_by_domain=counts,
   double_miss=dead,miss_fraction=dead/m if m else None,overall_zero=dead/len(rows),paired_discordances=diff,
   gate_met=(m>=5 and 5*dead<=m and dead<=2),unrepresented_domains=sorted(d for d,k in counts.items() if k==0),
   needs_human_review=True,allow_paid=False)
def tests():
 ids=json.loads(LOCK.read_text())['probe10']
 def data(m,z):
  return [dict(id=j,checks_ok=True,prefix_solved=i>=m,on0=(i>=z if i<m else None),on4=False if i<m else None) for i,j in enumerate(ids)]
 n=0
 for m in range(11):
  for z in range(m+1):
   result=assess(data(m,z),19_920_000)
   assert result['valid'] and result['gate_met']==(m>=5 and z<=floor(m/5)) and not result['allow_paid']
   n+=1
 bad=data(10,2);bad[0]['on4']=None
 miss=data(10,2);miss[3]['checks_ok']=False
 duplicate=data(10,1);duplicate[2]=duplicate[0]
 errors=[(data(10,2),20_000_001,0),(data(5,0),1,1),(data(5,1)[:-1],0,0),(bad,0,0),(miss,0,0),(duplicate,0,0)]
 for args in errors:
  res=assess(*args)
  assert not res['valid'] and not res['allow_paid']
 return dict(synthetic=True,lock_sha=hashlib.sha256(LOCK.read_bytes()).hexdigest(),all_counts_tested=n,incomplete_or_over_budget_rejected=len(errors),
             max_requests=320,retry_slots=12,conditional_cap_micros=60_000,required_micros=332*60_000,allow_paid=False)
if __name__=='__main__':
 out=tests()
 (ROOT/'audit/probe_test.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n'); print(out)
