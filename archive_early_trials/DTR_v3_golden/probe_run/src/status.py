from base import *
import sqlite3,collections
if __name__=='__main__':
    if (LOG/'execution.log').exists():print('\n'.join((LOG/'execution.log').read_text().splitlines()[-6:]))
    if (LOG/'workers.jsonl').exists():print('workers',len(rows(LOG/'workers.jsonl')))
    db=LOG/'probe.sqlite'
    if not db.is_file():exit()
    c=sqlite3.connect(db.as_uri()+'?mode=ro',uri=True)
    print('seats',c.execute('select status,count(*) from seats group by status').fetchall())
    print('max reserved=',c.execute('select max(exposure_u)/1e6 from waves').fetchone()[0])
    s=collections.Counter()
    for r in c.execute('select answer from seats where answer is not null'):
        x=json.loads(r[0])
        s[(x.get('http'),x.get('finish'),x.get('model'),x.get('failure'))]+=1
    print('responses',s.most_common(8))
    if (LOG/'cost.jsonl').exists():
        b=rows(LOG/'cost.jsonl');print('meter',len(b),b[-1]['label'],[str(D(b[-1][k])-D(b[0][k])) for k in ('used','success_calls','failed_calls','total_tokens')])
    if (DATA/'selection.json').exists():print('schedule',read(DATA/'selection.json')['selected'])
    print('frozen',sum(1 for z in (DATA/'frozen').glob('*.json')),'blocks',sum(1 for z in (DATA/'blocks').glob('*/*.json')),'time',utctime())
