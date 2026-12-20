from base import *
import sqlite3,collections
def run():
    if (LOG/'execution.log').exists():print('\n'.join((LOG/'execution.log').read_text().splitlines()[-3:]))
    db=LOG/'main.sqlite'
    if not db.exists():print('boot',utctime());return
    suffix='&immutable=1' if (ROOT/'MAIN_STEP5_CLOSED').exists() else ''
    c=sqlite3.connect(db.as_uri()+'?mode=ro'+suffix,uri=True)
    c.row_factory=sqlite3.Row
    c.execute('begin')
    b=c.execute('select * from totals').fetchone()
    if not b:return
    x=c.execute('select used from meters order by id limit 1').fetchone()
    if x is None:return
    first=D(x[0]);peak=max(D(x[0]) for x in c.execute('select used from meters'))
    print(utctime(),'valid',b['n'],'failed',b['f'],'429',c.execute('select count(*) from usage where code=429').fetchone()[0],'transport',c.execute('select count(*) from usage where code=0').fetchone()[0],'tokens',b['total'],'cash',peak-first,
        'held',c.execute("select count(*) from seats where status in ('reserved','inflight','unknown')").fetchone()[0])
    print('phase quotas',[(x[0],x[1]) for x in c.execute("""select case when arm='prefix' then 'prefix' when arm like 'rep_%' then 'repeat' else 'main' end ptype,count(*) from seats where status='ok' group by ptype""")])
    c.close()
    s=DATA/'selection.json'
    if s.exists():
        v=read(s)
        print('eligible and enrolled',len(v['unsolved']),len(v['selected']),'by domain',v['counts'],'repeated',len(v['repeated']))
    print('frozen',sum(1 for _ in (DATA/'frozen').glob('*.json')),'progress',rows(LOG/'progress.jsonl')[-1] if (LOG/'progress.jsonl').exists() else 'awaiting')
    if (LOG/'stops.jsonl').exists():print('historical stops',len(rows(LOG/'stops.jsonl')))
if __name__=='__main__':run()
