"""Additional text overlap audit on local public statements only. No solution inputs."""
from common import *
from provenance import inputs
import unicodedata
def normalized(s):
 t=unicodedata.normalize('NFKC',s).lower()
 t=re.split(r'prove that the answer is|the final answer',t)[0]
 t=re.sub(r'\\(?:left|right|quad|qquad|,|;|!|:|displaystyle|text|mathrm|operatorname|bigg?|cdot|tag|begin|end|qquad|dfrac|tfrac)\b','',t)
 return re.sub(r'''[\s\[\](){}$\\.,;:"'!?，。；：]''','',t)
def compare(save=True,items=None):
 fs,ms=inputs();valid=(V2/'data/Valid.lean').read_text()
 tags={k:s for s,k in re.findall(r'(?ms)^/--(.*?)-/\s*theorem\s+(\S+)',valid)}
 qs=list(rows(AUDIT/'statements.jsonl')) if items is None else items
 ids={x['id']for x in qs};texts={};evidence=[];idx=collections.defaultdict(list)
 hints=[];seen={};grams={}
 for q in [*rows(AUDIT/'history_checked.jsonl'),*qs]:
  j=q['id']
  s=tags.get(q['src_name'],'') if j in ms else fs[int(j[1:])]['refined_statement'] or ''
  t=normalized(s);u=re.sub('[0-9]+','N',t)
  assert len(t)>0,j
  evidence.append(dict(id=j,old=j not in ids,text_sha=sha(s),clean_sha=sha(t),number_free_sha=sha(u)))
  gram={t[k:k+5] for k in range(len(t)-4)}
  if j in ids:
   count=collections.Counter(v for g in gram for v in idx[g])
   for v,c in sorted(count.items()):
    frac=2*c/(len(gram)+len(grams[v]))
    if frac>=0.52:
     hints.append(dict(id=j,other=v,old=v not in ids,dice=round(frac,4)))
   for key,z in [('text',t),('number_free',u)]:
    if (key,z) in seen:
     hints.append(dict(id=j,other=seen[(key,z)],old=seen[(key,z)] not in ids,dice=key))
  for g in gram:idx[g].append(j)
  seen['text',t]=seen['number_free',u]=j
  texts[j]=t;grams[j]=gram
 if save:
  write_csv(AUDIT/'natural_fingerprints.csv',evidence)
  write_csv(AUDIT/'natural_neighbors.csv',hints,['id','other','old','dice'])
 else:
  for name,data in [('natural_fingerprints.csv',evidence),('natural_neighbors.csv',hints)]:
   assert list(csvrows(AUDIT/name))==[{k:str(v) for k,v in t.items()} for t in data]
 print('natural statement fingerprints',len(evidence),'review pairs',len(hints))
 return hints,texts
if __name__=='__main__':
 a,b=compare()
 for r in a[:38]:print(r['dice'],r['id'],r['other'],str(b[r['id']])[:48],str(b[r['other']])[:48])
