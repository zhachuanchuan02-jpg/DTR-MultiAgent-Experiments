"""Offline-only, response-free counterbalancing and wave arithmetic.
Positions are enrollment slots, not guesses about which IDs will be eligible.
"""
from pathlib import Path
import collections,csv,hashlib,json,itertools,sys
BASE=Path(__file__).resolve().parent
ROOT=BASE.parent
D=['alg','num','dis','fun'];LABEL='DTR-v3-offline-locked-01/slot/1'
SEATS=(1,2,3,4);P=list(itertools.combinations(SEATS,2))
ARMS6=['on0','on2','on4','off0','off2','off4']
ARMS8=['on0','on1','on2','on3','on4','off0','off2','off4']
HELD=['keep','reset4','random2','whom','when','control']
def tag(p,x):return hashlib.sha256((LABEL+'|'+str(p)+'|'+str(x)).encode()).hexdigest()
def order(p,ls):return sorted(ls,key=lambda x:tag(p,x))
def domain(i):return D[(i-1)%4]
def vector(g):return ''.join(str(i) for i in g)
def frame(space):
 # 12 permutations of four elements. Indexed by a nonzero multiplier and a shift
 # in the field of four elements. Each ordered two-position exposure is balanced.
 mul=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
 names=order(space+' seats',SEATS);roles=order(space+' roles',SEATS)
 out=[]
 for a in (1,2,3):
  for b in range(4):
   s=tuple(names[x^b] for x in mul[a])
   r=tuple(roles[x^mul[mul[2][a]][b]] for x in mul[mul[a][a]])
   out.append((s,r,tuple(r[s.index(z)] for z in SEATS)))
 return out
def eight(space):
 # The incomplete 8-slot tail is also balanced in each position and half-reset pair.
 seq=['1234','3124','4123','2341','2431','4312','1243','3412']
 rotation=[0,0,2,1,2,1,3,3]
 seats=order(space+'-s',SEATS);roles=order(space+'-r',SEATS)
 out=[]
 for i in order(space+'-8',range(8)):
  x=tuple(int(j)-1 for j in seq[i])
  ss=tuple(seats[j] for j in x);rr=tuple(roles[(j+rotation[i])%4] for j in x)
  out.append((ss,rr,tuple(rr[ss.index(z)] for z in SEATS)))
 return out
def pair(x,j):return tuple(sorted(x[j][:2]))
def balanced(xs):
 # Each count must equal floor or ceil of its exact fractional target.
 def even(it,choices):
  counts=collections.Counter(it);v=[counts[t] for t in choices]
  return max(v)-min(v)<=1
 return (all(even((pair(x,j) for x in xs),P) for j in (0,1))
  and all(even((v for x in xs for v in x[j][:k]),SEATS) for j in (0,1) for k in (1,2,3))
  and all(even((x[2][seat] for x in xs),SEATS) for seat in range(4)))
def base_slots(n):
 slots={};repeat=[]
 for phase,seq in [('common',range(1,73)),('extra',range(73,121)),('overflow',range(121,n+1))]:
  by={d:order(phase+d,[i for i in seq if domain(i)==d]) for d in D}
  count=len(seq)
  for k in range((count+11)//12):
   ids=order(phase+str(k),[i for d in D for i in by[d][3*k:3*k+3]])
   if phase=='common' and k==0:repeat=ids
   slots.update(zip(ids,(eight if len(ids)==8 else frame)(phase+str(k))))
 return slots,sorted(repeat)
def extra_six(slots,rep):
 # The 18-repeat tier has nine exposures per seat for a half reset.
 # Six additional slots cover each pair once with balanced marginal roles.
 avoid=set(rep)
 options={p:order('extra-'+str(p),[i for i in range(1,121) if i not in avoid and pair(slots[i],0)==p]) for p in P}
 def visit(chosen,rpairs,counts,key):
  if len(chosen)==6:
   if min(counts[d] for d in D)>=1 and balanced([slots[i] for i in chosen]):return chosen
   return
  for i in options[P[len(chosen)]]:
   d=domain(i);x=slots[i];r=pair(x,1)
   if r in rpairs or counts[d]>=2:continue
   # at most two of any seat/role in the first/last position or seat-role cell
   terms=[(j,k,x[j][k]) for j in [0,1] for k in [0,3]]+[(2,k,x[2][k]) for k in range(4)]
   if any(key[t]>=2 for t in terms):continue
   ans=visit(chosen+[i],rpairs|{r},counts+collections.Counter([d]),key+collections.Counter(terms))
   if ans:return ans
 ans=visit([],set(),collections.Counter(),collections.Counter());assert ans
 return sorted(ans)
def arm_order(armset,j,label):
 width=len(armset);block=(j-1)//width;idx=(j-1)%width
 prefix=label+'-'+str(block)
 arm=order(prefix+'-arm',armset)
 rot=order(prefix+'-rotation',range(width))[idx]
 return arm[rot:]+arm[:rot]
def exposure(xs):
 def counts(it,vals):
  h=collections.Counter(it)
  return [h[i] for i in vals]
 return dict(n=len(xs),half_seat=counts((pair(x,0) for x in xs),P),half_role=counts((pair(x,1) for x in xs),P),
    position_by_seat=[counts((x[2][i] for x in xs),SEATS) for i in range(4)],
    reset_counts={str(k):[counts((v for x in xs for v in x[j][:k]),SEATS) for j in range(2)] for k in (1,2,3)})
def simulate_gate(tier,unsolved):
 n={'A':72,'B':120,'C':120}[tier]
 assert len(unsolved)==320 and all(type(x)==bool for x in unsolved)
 by={d:[] for d in D}
 for i,u in enumerate(unsolved,1):
  if u:by[domain(i)].append(i)
 unmet={d:n//4-len(xs) for d,xs in by.items() if len(xs)<n//4}
 if unmet:return dict(allow_suffix=False,missing=unmet)
 return dict(allow_suffix=True,stage2_positions=[by[domain(i)][(i-1)//4] for i in range(1,n+1)])
def write(name,data,check):
 import io
 s=io.StringIO(newline='');w=csv.DictWriter(s,list(data[0]),lineterminator='\n')
 w.writeheader();w.writerows(data)
 f=BASE/name
 if check:assert f.read_text()==s.getvalue(),name
 else:f.write_text(s.getvalue())
def build(check=False):
 slots,ab=base_slots(320);c=sorted(ab+extra_six(slots,ab));stats={};buckets=[]
 assert len(slots)==320
 for i,x in sorted(slots.items()):
  s,r,rs=x
  assert all(sorted(p)==list(SEATS) for p in x) and tuple(rs[j-1] for j in s)==r
  row=dict(slot=i,domain=domain(i),domain_slot=(i-1)//4+1,roles_by_seat=vector(rs),reset_order=vector(s),role_order=vector(r),
     main6=' '.join(arm_order(ARMS6,i,'six')),main8=' '.join(arm_order(ARMS8,i,'eight')),repeat6='',repeat8='')
  for name,rep,arms in [('repeat6',ab,ARMS6),('repeat8',c,ARMS8)]:
   if i in rep:
    order2=arm_order(arms,rep.index(i)+1,name)
    row[name]=' '.join(order2)
  buckets.append(row)
 for name,rep in [('A',range(1,73)),('B_C',range(1,121)),('all_320',range(1,321)),('AB_repeat',ab),('C_repeat',c)]:
  xx=[slots[i] for i in rep]; assert balanced(xx)
  stats[name]=exposure(xx)
  stats[name]['domains']=dict(collections.Counter(domain(i) for i in rep))
 for name,arms in [('main6',ARMS6),('main8',ARMS8),('repeat6',ARMS6),('repeat8',ARMS8)]:
  assert all(sorted(b[name].split())==sorted(arms) for b in buckets if b[name])
  actual=[b[name].split() for b in buckets[:120] if b[name]]
  for pos in range(len(arms)):
   counts=collections.Counter(x[pos] for x in actual)
   assert max(counts[a] for a in arms)-min(counts[a] for a in arms)<=1
 for v in buckets:
  for suf in ['6','8']:assert v['repeat'+suf]!=v['main'+suf],v
 for tier,n,k,r in [('A',72,6,12),('B',120,6,12),('C',120,8,18)]:
  gated=simulate_gate(tier,[i//4%2==0 for i in range(320)])
  assert gated['allow_suffix'] and len(set(gated['stage2_positions']))==n
  assert not simulate_gate(tier,[i%4!=0 for i in range(320)])['allow_suffix']
  b=next(row for row in csv.DictReader((BASE/'budget.csv').open()) if row['tier']==tier)
  assert int(b['total_calls'])==320*8+(n+r)*k*12+80*(8+6*12)
  assert int(b['all_calls'])==320*8+(320+r)*k*12+80*(8+6*12)
  if k==6:assert balanced([slots[i] for i in range(1,n+1)])
 write('stage2_slots.csv',buckets,check)
 for stage,total,arms in [('stage3',80,HELD),('probe',10,['on0','on4'])]:
  a=[];xx=[]
  for i in range(1,total+1):
   s,r,rs=(eight(stage+'-tail')[i-73] if total==80 and i>72 else frame(stage+str((i-1)//12))[(i-1)%12]);xx.append((s,r,rs))
   a.append(dict(position=i,roles_by_seat=vector(rs),reset_order=vector(s),arm_order=' '.join(arm_order(arms,i,stage))))
  write(stage+'_slots.csv',a,check)
  stats[stage]=exposure(xx)
  if stage=='stage3':assert balanced(xx)
 out=dict(scope='offline design, no calls',repeat_AB=ab,repeat_C=c,exposures=stats,
       seed_label=LABEL,seed_rule='first 31 bits of SHA256(label|stage|id|block|round|seat), independent of arm',arm_sets=dict(AB=ARMS6,C=ARMS8,heldout=HELD),
       all_gates_synthetic=True,conditional_candidate_shortage_rejected=True)
 f=ROOT/'audit/schedule_test.json'
 if check:assert out==json.loads(f.read_text())
 else:f.write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
 print('repeat AB',ab,'C',c,'checks ok')
 return out
if __name__=='__main__':build('--check' in sys.argv)
