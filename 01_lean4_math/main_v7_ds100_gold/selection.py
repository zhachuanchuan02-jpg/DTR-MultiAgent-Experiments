"""Ordered rolling window, also replayed by the offline report."""
from collections import deque,Counter
from common import DOM,require

WIDTH=6

def select(pool,n,submit):
    quota,remainder=divmod(n,len(DOM))
    counts=Counter()
    pending=deque()
    chosen=[]
    reserve=[]
    candidates=iter(pool)
    def advance():
        q=next(candidates,None)
        if q is not None:pending.append((q,submit(q)))
    for _ in range(WIDTH):advance()
    complete=False
    while pending:
        q,future=pending.popleft()
        snap=future.result()
        if complete:continue  # drain and audit the bounded in-flight tail
        if not snap['solved']:
            domain=q['domain']
            require(domain in DOM,'unknown domain')
            if counts[domain]<quota:
                chosen.append((q,snap))
                counts[domain]+=1
            else:reserve.append((q,snap))
        complete=len(chosen)==n-remainder and len(reserve)>=remainder
        if not complete:advance()
    return chosen+reserve[:n-len(chosen)]
