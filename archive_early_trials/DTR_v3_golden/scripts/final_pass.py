"""Second, independent run for every item in the final selection.
Only offline Mathlib modules. Run from the project root with python3 -B.
"""
from evidence import *
from verify import Worker,execute
def run():
 qs=list(rows(WORK/'selected.jsonl'))
 ps=list(rows(WORK/'proof_final.jsonl'))
 assert len(qs)==len(ps)==416 and [x['id'] for x in qs]==[x['id'] for x in ps]
 w=Worker()
 try:
  w.start()
  for name,op,items,p in [('rescreen','screen',qs,''),('independent_proofs','proof',ps,None),('additional_checks','proof',qs,'by\n  decide'),('kernel_checks','proof',qs,'by\n  decide +kernel')]:
   path=WORK/(name+'.jsonl')
   tasks=[(q,op,p if p is not None else q['proof']) for q in items]
   print('validation',name,len(tasks),flush=True)
   execute(tasks,path,1,w)
   table={r['job_sha']:r for r in rows(path)}
   for q,operation,term in tasks:correct(q,table[job(q,operation,term)],operation,term)
   print('verified',name,len(tasks),flush=True)
 finally:w.close()
if __name__=='__main__':run()
