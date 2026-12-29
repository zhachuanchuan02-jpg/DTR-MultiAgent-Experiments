"""Recover extra v2 types using their source opens; also check for direct decision proofs."""
from review import *
from supplement import upgrade
def jobs():
 for q in rows(AUDIT/'history_checked.jsonl'):
  if q.get('type_hash'):continue
  q=upgrade(q)
  q['opens']=q.get('original_opens','')
  if q['id']=='F3673':q['opens']='open Polynomial'
  yield q,'type',''
 for q in eligible().values():
  yield q,'proof','by\n  decide'
def collect():
 path=WORK/'additional_checks.jsonl'
 rec={r['job_sha']:r for r in rows(path)}
 history=list(rows(AUDIT/'history_checked.jsonl'))
 extra=[]; solved=[];missing=[];reasons=[];matches=[];dec=[]
 for q,op,p in jobs():
  k=sha(line([q['id'],request(q,op,p),file_digest]))
  if k not in rec:
   missing.append(q['id']);continue
  r=rec[k]
  if op=='type':
   if r['pass_check']:
    extra.append(dict(q,**{key:r[key] for key in ['type_hash','type_alpha','type_shape']},legacy_id=q['id']))
   else:reasons.append((q['id'],r.get('error',r.get('kind',''))[:102].replace('\n',' ')))
  else:
   if r['pass_check']:solved.append(q['id'])
   dec.append(r)
 b=bank(extra)
 for j,q in eligible().items():
  if collision(b,q):matches.append((j,collision(b,q)))
 print('recovered types',len(extra),'another match',matches,'not recovered',reasons)
 print('additional decide',len(dec),'instant solve',solved,'missing',missing[:12])
 assert not missing
 write_rows(AUDIT/'history_recovered.jsonl',extra)
 write_rows(AUDIT/'history_recovery_checks.jsonl',[r for r in rec.values() if r['op']=='type'])
 write_rows(WORK/'decide_all.jsonl',dec)
if __name__=='__main__':
 if sys.argv[1:]!=['report']:execute(list(jobs()),WORK/'additional_checks.jsonl',1)
 collect()
