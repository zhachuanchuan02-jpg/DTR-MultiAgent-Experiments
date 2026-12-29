"""Offline, synthetic worst-price event replay for the approved-size designs.
No network interface, no model, no proof input. Integer micro-yuan arithmetic.
"""
from pathlib import Path
from collections import Counter,deque
from decimal import Decimal
from random import Random
import json,csv
ROOT=Path(__file__).resolve().parents[1]
UNIT=1_000_000
def read(path):
 with (ROOT/path).open() as f:return list(csv.DictReader(f))
def scenario(b,lanes,all_arms):
 n=320 if all_arms else int(b['n']);arms=b['arms']
 # Candidate IDs here are only synthetic slot numbers.
 batches=[[(f'P-{i}',2) for i in range(320)]]
 samples=[]
 for r in read('design/stage2_slots.csv')[:n]:
  k=r['slot'];main=r['main'+arms].split();rep=r['repeat'+arms].split()
  assert len(main)==int(arms)
  samples.append((f'M-{k}',3*(len(main)+len(rep))))
 assert sum(w for _,w in samples)==3*(n+int(b['repeats']))*int(arms)
 batches.append(samples)
 batches.append([(f'H-{r["position"]}',2+3*len(r['arm_order'].split())) for r in read('design/stage3_slots.csv')])
 count=4*sum(w for batch in batches for k,w in batch)
 base='all' if all_arms else 'plan'
 assert count==int(b['all_calls' if all_arms else 'total_calls'])
 cap=100000 if all_arms else 160000
 funded=int(Decimal(b[base+'_reserve_'+('10' if all_arms else '16')])*UNIT)-20*UNIT
 attempts=int(b[base+'_attempts'])
 assert 0<funded<=4671*UNIT and funded==attempts*cap
 # Spend the entire retry quota on confirmed, paid failures. Allocate them
 # to different slots, including the last primary seat of the last round.
 rng=Random(20261215+lanes+count)
 failed=set(rng.sample(range(1,count),attempts-count-1))|{count}
 remaining=count;reserve=len(failed);locked=0;spent=0
 seen=set();completed=set();running={};peak=0
 def invariant():
  assert min(remaining,reserve,spent,locked)>=0
  assert spent+cap*(remaining+reserve+locked)==funded
  assert 0<=locked<=lanes*4
 invariant()
 for batch in batches:
  todo=deque(batch)
  while todo or running:
   for lane in range(lanes):
    if lane not in running and todo:
     k,w=todo.popleft()
     assert k not in completed and all(z[0]!=k for z in running.values())
     running[lane]=[k,w,{}]
    if lane in running and not running[lane][2]:
     k,w,pending=running[lane]
     for seat in range(4):
      key=(k,w,seat)
      assert key not in seen
      pending[seat]=count-remaining+1
      seen.add(key);remaining-=1;locked+=1
     peak=max(peak,locked);invariant()
   lane=rng.choice(tuple(running))
   k,w,pending=running[lane]
   s=rng.choice(tuple(pending))
   ordinal=pending[s];locked-=1;spent+=cap
   if ordinal in failed:
    failed.remove(ordinal)
    reserve-=1;locked+=1
   else:
    del pending[s]
    if not pending:
     if w==1:
      completed.add(k);del running[lane]
     else:running[lane][1]-=1
   invariant()
 assert (remaining,reserve,locked,len(failed))==(0,0,0,0)
 assert len(seen)==count and spent==funded and len(completed)==320+n+80 and peak==4*lanes
 return dict(tier=b['tier'],lanes=lanes,mode=base,base_seats=count,attempts=attempts,retries_spent=attempts-count,
             peak_seats=peak,all_seats_completed=True,initially_reserved_micros=funded,spent_micros=spent,final_hold=0)
def test():
 res=[scenario(b,n,all_arms) for b in read('design/budget.csv') for n in [3,4] for all_arms in [False,True]]
 return dict(synthetic=True,network_calls=0,probe_reserved_separately=20,scope='formal stages including retries, no reserve pilot',checks=res)
if __name__=='__main__':
 out=test();(ROOT/'audit/full_reserve_test.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
 print('full worst-price replays',len(out['checks']),'all completed')
