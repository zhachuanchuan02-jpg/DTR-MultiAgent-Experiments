from pool import *
from collections import Counter, defaultdict
import csv
old=read(ROOT.parent/'data/held_out.json')
past=read(ROOT.parent/'data/calibration.json')+read(ROOT.parent/'gate15/data/calibration.json')
prior=old+past
reuse=[q for q in old if q['stratum']=='C']
kept={'alg':'F4577 M047 M123 F0014 F0661 F0694 F4472 F2006 F3822 F4607 F0738 M240 F1314','num':'M101 F0130 F0140 M006 F1169 M043 M093','dis':'M183 M173 M090','fun':'F5359 F2453 F2574 M005 M023 M136'}
subject={j:k for k,v in kept.items() for j in v.split()}
assert set(subject)=={x['id'] for x in reuse}
orig={x['id']:x for x in frame()}
def tag(q):
 t=q['binders']+' : '+q['goal'];j=q['id']
 if re.search(r'Finset|Fintype|\.card|\.powerset|Nat\.choose|Nat\.factorial|∑|∏|List |Multiset|↪|Equiv\.Perm|ℕ\s*→\s*[ℕℝℤℚ]',t):return 'dis'
 if re.search(r'\b(?:log[b]?|cos|sin|tan|exp|arccos|arctan|rpow|deriv|StrictMono|Monotone|Tendsto|Continuous|Differentiable)\b|Surjective|Injective|Bijective|∫|IsGreatest.*ℝ|IsLeast.*ℝ|[ℝℚ]\s*→\s*[ℝℚ]',t):return 'fun'
 if re.search(r'Nat\.(?:Prime|gcd|Coprime|lcm|ModEq)|∣|%|ZMod|\.Prime|Odd |Even |Coprime|\.gcd|\.lcm',t) or 'numbertheory' in q['src_name']:return 'num'
 return 'alg'
def inventory():
 skip={q['id'] for q in prior}
 seen={q['skeleton_sha'] for q in prior};alpha={q['alpha_sha'] for q in prior}
 hist={q['id']:q['eligible'] for f in ['screen','formal_screen'] for q in rows(ROOT.parent/'data'/(f+'.jsonl'))}
 for j,q in orig.items():
  h=sha(normal(q,True));b=sha(normal(q))
  if j in skip or hist.get(j)==False or h in seen or b in alpha:continue
  seen.add(h);alpha.add(b)
  yield q
if __name__=='__main__':
 bag=defaultdict(list)
 for q in inventory():
  j=q['id']; k=j[0]+tag(q);s=show(q)
  if j[0]=='F':
   if re.search('→ *[ℝℤℕℚ]',s):k+='V'
   elif len(s)<70:k+='S'
  bag[k].append(s)
 for k,v in bag.items():(ROOT/'qa'/(k+'.txt')).write_text('\n'.join(v)+'\n')
 print({k:len(v)for k,v in bag.items()})
 print(len(orig),sorted(set(subject)-set(orig)))
