"""Pre-specified engineering probes, chosen entirely from prefix outcomes."""
from common import *
from collections import Counter
from team import load_frozen,event_path
from pilot import selected
def pick(qs):
    score={};remain=set()
    for q in qs:
        p=read(event_path(q,'prefix'));s=load_frozen(q)
        require(p['origin']==s['sha'] and s['body']['events_sha']==sha(p['events']),'prefix mismatch')
        if p['solved']:continue
        i=q['id'];remain.add(i)
        errors=Counter(e['error'] for e in p['events'] if e['error'])
        score[i]=dict(facts=sum((e['lemma'] or {}).get('ok',False) for e in p['events']),repetitions=sum(n-1 for n in errors.values() if n>=2),tie=sha(['Gate1-pick',q['decl_sha']]))
    out=[]
    for criterion in ('facts','repetitions',None):
        if not remain:break
        winner=min(remain,key=lambda i:(-score[i].get(criterion,0),score[i]['tie']))
        out.append(winner);remain.remove(winner)
    return out,score
if __name__=='__main__':
    subset,scores=pick(selected()[0])
    print('prefix-only ranking',[(k,scores[k]['facts'],scores[k]['repetitions']) for k in scores])
    print('inspection order',subset)
    require(len(subset)>=2,'not enough unsolved prefixes')
    put(ROOT/'data/inspection.json',subset,locked=True)
    put(ROOT/'analysis/inspection_scores.json',scores,locked=True)
