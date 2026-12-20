"""A supplementary similarity review to find restatements missed by strict hashes."""
from common import *
import difflib,math
def features(q):
 s=normal(q).replace('Finset.','').replace('Set.','').replace('Real.','')
 s=re.sub(r'V[A-Z]|[α-ωa-z](?=[^a-z]|$)','v',s)
 s=re.sub(r'[ℝℕℤℚℂ]','T',s)
 s=re.sub(r'\d+','0',s)
 s=re.sub(r':T|v:|[,:.]','',s)
 s=re.sub('[<>≤≥]','<',s)
 return s
def near(items,history):
 seen={};index=collections.defaultdict(list)
 for q in history+items:
  j=q['id'];s=features(q)
  f=collections.Counter(s[i:i+3] for i in range(len(s)-2))
  if j not in historyIDs:
   score=collections.Counter()
   for trigram,c in f.items():
    for k,w in index[trigram]:score[k]+=min(w,c)
   for k,v in score.items():
    t=seen[k]
    cov=v/max(1,min(len(s),len(t))-2)
    dice=2*v/max(1,len(s)+len(t)-4)
    if dice<.52 and not (cov>=.85 and min(len(s),len(t))>=16):continue
    val=max(difflib.SequenceMatcher(None,u,z,autojunk=False).ratio() for u,z in [(s,t),(t,s)])
    if dice>=.66 or val>=.72 or s==t or (cov>=.96 and min(len(s),len(t))>=20):
     yield dict(id=j,other=k,history=k in historyIDs,dice=round(dice,4),coverage=round(cov,4),align=round(val,4),form=s,other_form=t)
  seen[j]=s
  for trigram,c in f.items():index[trigram].append((j,c))
historyIDs={q['id'] for q in rows(AUDIT/'history_checked.jsonl')}
if __name__=='__main__':
 from overview import proved
 matches=sorted(near(list(proved().values()),list(rows(AUDIT/'history_checked.jsonl'))),key=lambda x:-max(x['align'],x['dice']))
 write_rows(WORK/'near.jsonl',matches)
 print('review pairs',len(matches),'vs history',sum(e['history'] for e in matches))
 for v in matches[:48]:print(v['id'],'old' if v['history'] else 'new',v['other'],v['align'],v['dice'],v['form'][:58],v['other_form'][:45])
