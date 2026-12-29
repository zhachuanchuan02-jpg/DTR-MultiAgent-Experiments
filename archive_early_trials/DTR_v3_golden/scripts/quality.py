"""Check direct decision procedures separately from the 8 pre-specified tests."""
from review import *
from extra_audit import collect
def key(q,p):return sha(line([q['id'],request(q,'proof',p),file_digest]))
def main():
 qs=eligible()
 if '--report' not in sys.argv:
  execute([(q,'proof','by\n  decide') for q in qs.values()],WORK/'additional_checks.jsonl',1)
  execute([(q,'proof','by\n  decide +kernel') for q in qs.values()],WORK/'kernel_checks.jsonl',1)
 for f,p in [('additional_checks','decide'),('kernel_checks','decide +kernel')]:
  log={r['job_sha']:r for r in rows(WORK/(f+'.jsonl'))}
  res=[]
  for q in qs.values():
   r=log.get(key(q,'by\n  '+p),{})
   k=r.get('result',{}).get('kind',r.get('kind','MISSING'))
   if k!='fail':res.append([q['id'],k])
  print(f,len(qs),len(res),res[:18],flush=True)
 if '--final' in sys.argv:collect()
if __name__=='__main__':main()
