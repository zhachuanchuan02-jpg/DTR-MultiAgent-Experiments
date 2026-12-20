"""Offline, read only the two public-facing result tables of v2. Currency unit is CNY."""
from common import *
from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR
from statistics import mean,quantiles,median
from datetime import datetime
from math import comb,ceil
from random import Random
import heapq
AN=V2/'stage2/analysis'
def summary(v):
 return dict(n=len(v),mean=round(mean(v),8),median=round(median(v),8),p90=round(quantiles(v,n=10,method='inclusive')[-1],8),maximum=round(max(v),8))
def trace():
 c=list(csvrows(AN/'calls.csv')); a=list(csvrows(AN/'cost_by_arm.csv'))
 assert len(c)==5448 and len(a)==454
 per_round=collections.defaultdict(list)
 for r in c:per_round[(r['q'],r['arm'],int(r['round']))].append(r)
 assert all(sorted(x['seat'] for x in v)==list('1234') for v in per_round.values())
 assert len(per_round)==1362
 groups={'prefix':[],'suffix':[]}; blocks={'prefix':[],'suffix':[]}
 for x in a:
  rds=[]
  for i in ([1,2,3] if x['arm']=='prefix' else [4,5,6]):
   rr=per_round[(x['q'],x['arm'],i)]
   rds.append(max(float(r['latency_s']) for r in rr))
  k='prefix' if x['arm']=='prefix' else 'suffix'; groups[k].extend(rds);blocks[k].append(tuple(rds))
 start=min(datetime.fromisoformat(x['start']) for x in c)
 end=max(datetime.fromisoformat(x['end']) for x in c)
 span=(end-start).total_seconds()
 vals=[float(x['amount_cny']) for x in a]
 assert abs(sum(vals)-177.9418)<.0001
 hist={'cost':summary(vals),'per_call':summary([float(x['cny']) for x in c]),'round_s':{k:summary(v) for k,v in groups.items()},'wall_s':span,'non_response_overhead_s_per_round':(span-sum(sum(v) for v in groups.values()))/len(per_round),'cost_detail':{k:summary([float(x['amount_cny']) for x in a if (x['arm']=='prefix')==(k=='prefix')]) for k in groups},'inputs':{f:file_sha(AN/f) for f in ['calls.csv','cost_by_arm.csv']}}
 return hist,blocks
def makespan(lengths,n):
 q=[0.]*n
 for s in lengths:heapq.heapreplace(q,q[0]+s)
 return max(q)
def prefix_span(lengths,n):
 # Formal Stage 2 uses one serial chain per field before the eligibility gate.
 q=[0.]*n;last=[0.]*4
 for i,x in enumerate(lengths):
  t=max(q[0],last[i%4])+x
  heapq.heapreplace(q,t);last[i%4]=t
 return max(q)
def simulate(blocks,n_pool,n,k,r,overhead,slowdown=1.0,reps=160):
 # One queue for independent two-round prefixes. Separate queue for complete question blocks.
 rnd=Random(20261214+n*100+k);m={i:[] for i in [1,3,4]}
 for _ in range(reps):
  pre=[sum(rnd.choice(blocks['prefix'])[:2])*slowdown+2*overhead for j in range(n_pool)]
  rep=set(rnd.sample(range(n),r))
  suffix=[sum(sum(rnd.choice(blocks['suffix']))*slowdown+3*overhead for h in range(k*(1+int(j in rep)))) for j in range(n)]
  for i in m:m[i].append(((prefix_span(pre,i) if n_pool>=240 else makespan(pre,i))+makespan(suffix,i))/3600)
 return {str(i):{k:round(v,3) for k,v in summary(x).items() if k in ['mean','p90','maximum']} for i,x in m.items()}
def cash(x):return str(x.quantize(D('.01'),rounding=ROUND_CEILING))
def plan(n_pool,held=80):
 hist,blocks=trace();out=[]
 for tier,n,k,r in [('A',72,6,12),('B',120,6,12),('C',120,8,18)]:
  p=n_pool*8; m=n*k*12; rep=r*k*12; hv=held*(8+6*12);c=p+m+rep+hv
  trials=(c+19)//20
  # Zero cache credits assumed. Never treat an observed quantile as a cap.
  arm=D(c)/12;worst=(c+trials)*D('.16')+20
  row=dict(tier=tier,n=n,arms=k,repeats=r,stage2_candidates=n_pool,heldout=held,prefix_calls=p,main_calls=m,repeat_calls=rep,heldout_calls=hv,total_calls=c,arm_equiv=str(round(arm,4)),mean_plus_probe=cash(D(c)*D('.39')/12+20),p90_plus_probe=cash(D(c)*D('.63')/12+20),full_prefix_p90_plus_probe=cash(D(n_pool+held+(n+r)*k+held*6)*D('.63')+20),retry_allowance=trials,hard_reserve_at_016=cash(worst),balance_after_reserve=cash(D(4691)-worst),historical_max_plus_probe=cash(D(n_pool+held+(n+r)*k+held*6)*D(str(hist['cost']['maximum']))+20))
  # Optional expansion. The reserve covers every primary seat, including all four seats
  # on each candidate, as well as a separate retry fund. No access to any live balance.
  every=p+n_pool*k*12+rep+hv
  every_retries=(every+19)//20
  for suffix,calls,extra in [("plan",c,trials),("all",every,every_retries)]:
   row[suffix+"_attempts"]=calls+extra
   row[suffix+"_max_affordable_unit"]=str((D(4691-20)/D(calls+extra)).quantize(D('.0001'),rounding=ROUND_FLOOR))
   for rate in ('.10','.16'):
    reserve=D(calls+extra)*D(rate)+20
    row[suffix+"_reserve_"+rate[1:]]=cash(reserve)
    row[suffix+"_topup_"+rate[1:]]=cash(max(D(0),reserve-D(4691)))
  row.update(all_calls=every,all_retry_allowance=every_retries,all_mean_plus_probe=cash(D(every)*D('.39')/12+20),all_p90_plus_probe=cash(D(every)*D('.63')/12+20),all_full_prefix_p90_plus_probe=cash(D(n_pool+held+(n_pool+r)*k+held*6)*D('.63')+20))
  # Reserve-only stress scenario, explicitly separate from the ten-question pilot.
  dormant=6*32;reserve_trials=(dormant+19)//20
  row['whole_416_p90_plus_probe']=cash(D(every+dormant)*D('.63')/12+20)
  row['whole_416_full_prefix_p90_plus_probe']=cash(D(n_pool+held+(n_pool+r)*k+held*6+6*3)*D('.63')+20)
  row['whole_416_mean_plus_probe']=cash(D(every+dormant)*D('.39')/12+20)
  row['standby_calls']=dormant
  row['standby_attempts']=dormant+reserve_trials
  for rate in ('.10','.16'):
   sum_all=20+D(every+every_retries+dormant+reserve_trials)*D(rate)
   row['whole_416_reserve_'+rate[1:]]=cash(sum_all)
   row['whole_416_topup_'+rate[1:]]=cash(max(D(0),sum_all-D(4691)))
  row['whole_416_max_affordable_unit']=str((D(4691-20)/D(every+every_retries+dormant+reserve_trials)).quantize(D('.0001'),rounding=ROUND_FLOOR))
  out.append(row)
 timings={}
 for r in out:
  timings[r['tier']]={str(code):simulate(blocks,n_pool,r['n'],r['arms'],r['repeats'],over,slow) for code,over,slow in [('v2',hist['non_response_overhead_s_per_round'],1),('optimized',5,1),('optimized_slow',6,1.15),('stress',hist['non_response_overhead_s_per_round'],1.25)]}
  for lanes in [3,4]:r['avg_seconds_limit_'+str(lanes)]=round(43200*lanes/((r['main_calls']+r['prefix_calls']+r['repeat_calls'])/4),3)
 def at_least(a,b):return sum(comb(a,z) for z in range(b,a+1))/2**a
 probs={str(n):dict(total=at_least(n,120),balanced=at_least(n//4,30)**4) for n in sorted(set([240,264,288,320,336,n_pool])) if n%4==0}
 risk={}
 for pct in (30,35,40,45,50,55):
  pr=pct/100
  def at(n,k):
   return sum(comb(n,j)*pr**j*(1-pr)**(n-j) for j in range(k,n+1))
  risk[str(pct)]=dict(total=at(n_pool,120),balanced=at(n_pool//4,30)**4)
 stages={}
 for label,nn,kk,rr in [('heldout',held,6,0),('probe_maximum',10,2,0)]:
  stages[label]=simulate(blocks,nn,nn,kk,rr,hist['non_response_overhead_s_per_round'])
 pilot=[]
 for m in range(11):
  c=80+24*m
  pilot.append(dict(prefix_unsolved=m,total_calls=c,mean=cash(D(c)*D('.39')/12),p90=cash(D(c)*D('.63')/12),full_prefix_p90=cash(D(10+m*2)*D('.63')),dead_max=m//5,required_for_pilot_gate=(m>=5)))
 return dict(v2=hist,budgets=out,probe=pilot,main_hours=timings,independent_p50=probs,risk_by_percent=risk,other_stages_hours=stages,settings=dict(seed_base=20261214,replicates=160,balance_assumed=4691,probe_reserved=20,conditional_unit_caps=['.10','.16'],per_bucket_retry_fraction=0.05,prefix_rounds=2,suffix_rounds=3,seats=4))
if __name__=='__main__':
 x=plan(int(sys.argv[1]));dump(ROOT/'design/cost_and_time.json',x);write_csv(ROOT/'design/budget.csv',x['budgets']);write_csv(ROOT/'design/probe.csv',x['probe'])
 print('history',x['v2']['cost'],x['v2']['non_response_overhead_s_per_round']); print(x['independent_p50'])
 for r in x['budgets']:print(r['tier'],r['total_calls'],r['p90_plus_probe'],r['hard_reserve_at_016'],x['main_hours'][r['tier']]['v2']['4'],x['main_hours'][r['tier']]['optimized']['4'])
