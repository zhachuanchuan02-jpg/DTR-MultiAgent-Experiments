"""Record the screening funnel by candidate and declaration. No proof terms exported."""
from common import *
from verify import file_digest,request
def status(r):
 if r['pass_check']:return 'passed_eight'
 if r.get('kind'):return r['kind']
 for k in TACTICS:
  attempt=r.get('tests',{}).get(k,{})
  if attempt.get('ok'):return 'solved_'+k
  if attempt.get('kind')!='fail':return attempt.get('kind','not_run')
 raise ValueError(r['id'])
def record():
 a={r['id']:r for r in rows(AUDIT/'statements.jsonl')};history=clean_history_ids();final=[]
 for label,name in [('local','screen'),('extra','extra_checks'),('further','third_checks')]:
  pool={q['id']:q for q in rows(WORK/(label+'.jsonl'))}
  kept={q['id'] for q in rows(WORK/(label+'_passed.jsonl'))}
  for r in rows(WORK/(name+'.jsonl')):
   if r['op']!='screen':continue
   j=r['id'];q=pool[j]
   assert j not in history and r['decl_sha']==q['decl_sha']
   assert r['job_sha']==sha(line([j,request(q,'screen'),file_digest]))
   match=j in a and (r['job_sha']==sha(line([j,request(a[j],'screen'),file_digest])))
   if match:assert r['pass_check'] and j in kept and r['type_hash']==a[j]['type_hash']
   final.append(dict(batch=label,id=j,source=q['source'],decl_sha=r['decl_sha'],job_sha=r['job_sha'],outcome=status(r),after_batch_dedup=int(j in kept),release_input=int(match)))
 write_csv(AUDIT/'screening_inventory.csv',final)
 return summary()
def summary():
 ls=list(csvrows(AUDIT/'screening_inventory.csv'))
 q={r['id']:r for r in rows(AUDIT/'screens.jsonl')};old=clean_history_ids()
 ids={r['id'] for r in ls}
 assert ids.isdisjoint(old)
 jobs={r['job_sha'] for r in ls if r['release_input']=='1'}
 assert jobs=={x['job_sha'] for x in q.values()}
 assert all(r['outcome']=='passed_eight' for r in ls if r['release_input']=='1')
 drop={r['id'] for r in csvrows(AUDIT/'manual_exclusions.csv')}
 kept={r['id'] for r in ls if r['after_batch_dedup']=='1'}
 assert set(q).isdisjoint(drop) and (set(q)|drop)<=kept
 return dict(screen_attempts=len(ls),distinct_ids=len(ids),historical_intersection=0,after_batch_dedup=len(kept),
             retained_witnesses_before_review=len(drop|q.keys()),accepted=len(q),excluded_at_review=len(drop),
             screen_outcomes=dict(collections.Counter(r['outcome'] for r in ls)))
if __name__=='__main__':
 s=record();dump(AUDIT/'screening_totals.json',s);print(s)
