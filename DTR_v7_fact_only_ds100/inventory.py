"""Read only v6 plans and evidence of prefix screening. No credentials."""
from verifier import check_target
from core import *
from binders import args
from collections import Counter
D,T,A=[ROOT.parent/('DTR_v6_transplant_'+s) for s in ('ds_main50','ds_thinking50','astra63_low_ref')]
def inventory():
    seen=set()
    pools=[]
    def keys(q):
        return {(k,q[k]) for k in ('id','decl_sha','type_hash')}|{('statement',tuple(q[k] for k in ('opens','binders','goal')))}
    for d in D,T,A:
        p=d/'main50'
        pool=read(p/'plan.json')['pool']
        if d!=D:
            rows=list(map(json.loads,next((d/'pool').glob('*.jsonl')).read_text().splitlines()))
            assert len(rows)==len(pool)
            for row,q in zip(rows,pool):
                assert all(q[k]==row[k] for k in q if k!='assignment')
        pools.append(pool)
        ids={f.parent.name for f in p.glob('*/prefix')}
        assert ids<={q['id'] for q in pool}
        for k in ('id','decl_sha','type_hash'):
            assert len({q[k] for q in pool})==len(pool),k
        for q in pool:
            check_target(q)
            assert args(q['binders'])==q['args'] and q['assignment']==dict(roles=[1,2,3,4])
            if q['id'] in ids:seen.update(keys(q))
        print(d.name,len(pool),len(ids),len(list(p.glob('*/prefix/snapshot.json'))))
    old=read(D/'main50/excluded.json')
    seen.update(('id',i) for values in old.values() for i in values)
    print('v5 mapped',len(old),sum(map(bool,old.values())))
    for pool in pools:
        left=[q for q in pool if not keys(q)&seen]
        print('available',len(left),Counter(q['domain'] for q in left))
    assert not set.union(*(keys(q) for q in pools[0])) & set.union(*(keys(q) for q in pools[2]))
    return [q for q in pools[0 if ROOT.name.endswith('ds100') else 2] if not keys(q)&seen]
if __name__=='__main__':
    rows=inventory()
    path=ROOT/'pool/eligible.json'
    pin(path,rows)
    print(len(rows),fhash(path))
