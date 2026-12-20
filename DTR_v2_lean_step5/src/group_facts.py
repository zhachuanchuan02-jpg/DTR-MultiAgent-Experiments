"""Optional manual sensitivity coding, separate from automatic lexical counts."""
import csv,collections
from common import *
def read_csv(f):return list(csv.DictReader((ROOT/'analysis'/f).open()))
def group(strict):
    raw=read_csv('facts.csv');first={};unique={};mapping={}
    for a in raw:
        if a['arm']=='prefix':
            first[a['id'],a['alias']]=a['norm']
            unique.setdefault((a['id'],a['norm']),a['alias'])
    labels=list(csv.DictReader((ROOT/'data/fact_review.tsv').open(),delimiter='\t'))
    for x in labels:
        for alias in x['aliases'].split():
            g=first[x['id'],alias]
            require((x['id'],g) not in mapping and unique[x['id'],g]==alias,'mapping drift')
            mapping[x['id'],g]=x
    unmatched=[[i,k,g] for (i,g),k in unique.items() if (i,g) not in mapping]
    for i,k,g in unmatched:print(i,k,g)
    if strict:require(not unmatched,'unreviewed facts')
    data=[]
    for x in labels:
        names={first[x['id'],k] for k in x['aliases'].split()}
        subset=[r for r in raw if r['id']==x['id'] and r['arm']=='prefix' and r['norm'] in names]
        data.append(dict(**x,items=len(subset),by_seat=sorted({r['seat'] for r in subset}),public=any(r['public']=='1' for r in subset),private=any(r['public']=='0' for r in subset)))
    print('lexical',len(unique),'reviewed',len(mapping),'groups',len(data),'eligible',sum(r['eligible']=='1' for r in data))
    put(ROOT/'analysis/reviewed_facts.json',data)
    return data
if __name__=='__main__':
    import sys
    group('--interim' not in sys.argv)
