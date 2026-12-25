"""Rebuild the gold pool from two immutable candidate lists."""
from core import *
from common import DOM
from collections import deque, Counter
from verifier import check_target

def source(name):
    path=ROOT.parent/('DTR_v7_fact_only_'+name)/'pool/eligible.json'
    require(fhash(path)==path.with_name('digest').read_text().strip(),'source drift')
    return read(path)

def inventory():
    old=source('ds100')
    blocked={k:{q[k] for q in old} for k in ('id','decl_sha')}
    rows=[q for q in source('astra_big100') if all(q[k] not in v for k,v in blocked.items())]
    require(len(rows)==639 and all(len({q[k] for q in rows})==639 for k in blocked),'duplicates or size')
    result=[]
    for letters,size in [('BM',413),('F',226)]:
        queues=[deque(q for q in rows if q['id'][0] in letters and q['domain']==d) for d in DOM]
        require(sum(map(len,queues))==size,'segment')
        while any(queues):
            result.extend(queue.popleft() for queue in queues if queue)
    for q in result:check_target(q)
    return result

if __name__=='__main__':
    rows=inventory()
    path=ROOT/'pool/eligible.json'
    pin(path,rows)
    write(path.with_name('digest'),fhash(path)+'\n')
    print(len(rows),Counter(q['domain'] for q in rows),fhash(path))
