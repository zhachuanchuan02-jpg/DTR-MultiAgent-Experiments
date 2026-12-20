"""Pass the three nonexperimental sanity witnesses through the exact pilot
validator, with no lane to copy them into a model response or a snapshot.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from verifier import Worker
from common import *
from witness_check import BODIES
def test():
    qs={q['id']:q for q in read(ROOT/'data/calibration.json')}
    assert set(BODIES)==set(read(ROOT/'data/inspection.json'))
    result={}
    with Worker(exact=True) as w:
        for i,body in BODIES.items():
            x=w.verify(qs[i],body);print(i,x['ok'],x.get('error','')[:100])
            require(x['ok'] and x['decl_sha']==qs[i]['decl_sha'],'sanity')
            result[i]=dict(sha=x['source_sha'],axioms=x['proofs'][-1]['axioms'],decl=x['decl_sha'])
    put(ROOT/'analysis/sanity_filtered.json',dict(nonexperimental=True,checked=result))
if __name__=='__main__':test()
