"""Manual review leads; deliberately high recall, independent of the hard exclusion keys."""
from near import *
from review import *
def reduced(q):
 s=features(q)
 return re.sub(r'[A-Za-z0-9_]+','v',s)
def pairs():
 a=eligible();h=list(rows(AUDIT/'history_checked.jsonl'));items=list(a.values())
 links={}
 for e in near(items,h):
  links[e['id'],e['other']]=dict(e,kind='text')
 output=list(links.values());index=collections.defaultdict(list)
 def value(q,mode):
  x=normal(q)
  return tuple(sorted(re.findall(r'(?<![\d])(?:[1-9][0-9]+|[3-9])(?![\d])',x))) if mode=='digits' else ()
 for q in h+items:
  j=q['id'];v=value(q,'digits');s=reduced(q)
  if len(v)>=2 and (max(int(x) for x in v)>=10 or len(v)>=4):
   if j in a:
    for t,o in index[v]:
     if (j,t) in links:continue
     seq=difflib.SequenceMatcher(None,s,o,autojunk=False).ratio()
     if seq>.53 or len(set(v))>=3 and max(int(x) for x in v)>15:
      output.append(dict(id=j,other=t,history=t in historyIDs,dice=0.,coverage=0.,align=round(seq,4),form=s,other_form=o,kind='numbers'))
   index[v].append((j,s))
 return sorted(output,key=lambda z:(z['kind'],-max(z['align'],z['dice'])))
if __name__=='__main__':
 a=eligible()
 h={q['id']:q for q in rows(AUDIT/'history_checked.jsonl')}
 p=pairs()
 write_rows(WORK/'similar_review.jsonl',p)
 print('similar pairs',len(p))
 for i,e in enumerate(p):
  q=a[e['id']];r={**h,**a}[e['other']]
  if e['kind']=='numbers' or max(e['align'],e['dice'])>=.85:
   print(i,'old' if e['history'] else 'new',show(q).replace(' ','')[:62],show(r).replace(' ','')[:62])
