"""Sensitivity analysis only. Keep the registered novelty classification unchanged.
Try exactly the eight generic tactics on each accepted prefix private claim in
its original context, without any references to later or model-generated facts.
"""
from common import *
from pool import TRIVIAL
from verifier import Worker
import csv
def main():
    plan=read(ROOT/'data/semantic_lock.json')
    before=fhash(ROOT/'data/semantic_lock.json')
    qs={q['id']:q for q in read(ROOT/'data/calibration.json')}
    with (ROOT/'analysis/prefix_facts.csv').open() as f:
        candidates=[x for x in csv.DictReader(f) if x['public']=='0']
    results=[];start=utctime()
    with Worker(exact=True) as w:
        for c in candidates:
            q=qs[c['id']]; alias=c['alias']
            p=read(ROOT/'logs/runs'/q['id']/'prefix.json')
            e=next(e for e in p['events'] if f"L{e['round']}{e['seat']}"==alias)
            assert e['lemma']['source_sha']==c['proof_sha'] and c['goal']==e['lemma_goal'] and not e['shared']
            hits=[];attempts=[]
            for t in TRIVIAL:
                z=w.verify(q,t,{},(alias,c['goal']))
                assert not z.get('error','').startswith('safety:')
                if z['ok']:hits.append(t)
                attempts.append(dict(tactic=t,solves=z['ok'],source=z.get('source_sha'),
                 first_line=z.get('error','').splitlines()[:1],timeout='heartbeat' in z.get('error','')))
            results.append(dict(id=q['id'],alias=alias,group=c['group'],solves=hits,attempts=attempts))
    assert before==fhash(ROOT/'data/semantic_lock.json')
    put(ROOT/'analysis/private_tactics.json',dict(start=start,end=utctime(),affected_registration=False,
       semantic_lock=before,n=len(results),checks=len(candidates)*len(TRIVIAL),results=results))
    print([(c['id'],c['alias'],c['solves']) for c in results])
if __name__=='__main__':main()
