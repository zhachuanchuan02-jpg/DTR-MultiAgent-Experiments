"""Build a standalone reader using only the published index tables, no external requests."""
from pathlib import Path
import csv,json
here=Path(__file__).resolve().parent
root=here.parent
def table(name):
    with (root/name).open(encoding='utf-8-sig',newline='') as f:
        t=list(csv.DictReader(f))
    assert all(None not in r for r in t)
    return t
files=dict(matrix='overlap_matrix',sources='sources',ams='ams_23',comments='ams_answer_review')
data={k:table('evidence/'+v+'.csv') for k,v in files.items()}
data['budget']=table('checks/numeric/costs.csv')
assert [len(data[x]) for x in data]==[27,72,23,86,28]
assert all(sum(r['problem']==a['problem'] and r['month']==a['month'] for r in data['comments'])==int(a['teams']) for a in data['ams'])
s=(here/'index.template.html').read_text(encoding='utf-8')
encoded=json.dumps(data,separators=(',',':'),ensure_ascii=False).replace('<',r'\u003c').replace('>',r'\u003e').replace('&',r'\u0026')
(root/'output').mkdir(exist_ok=True)
(root/'output/evidence.html').write_text(s.replace('__DATA__',encoded),encoding='utf-8')
print('Index generated from',sum(map(len,data.values())),'table rows.')

