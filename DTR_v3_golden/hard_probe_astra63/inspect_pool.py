import re,json,csv
from pathlib import Path
here=Path(__file__).resolve().parent
data=here.parent.parent/'DTR_v2_lean_step5/data'
v=(data/'Valid.lean').read_text()
m={n:' '.join(t.split()) for n,t in re.findall(r'^theorem (\S+)\s*(.*?)\s*:=\s*by\b',v,re.S|re.M)}
d=json.loads((data/'FormalMATH_all.json').read_text())
with (here.parent/'pool/manifest.csv').open(newline='') as fh:old=list(csv.DictReader(fh))
assert len([x for x in m if '.variants.' not in x])==244
excluded={r['id'] for r in old}
avail={i:x for i,x in enumerate(d) if x['compiler_feedback_bool'] is True and x['source'] in ['omni','olympid','blue_prove','hardmath','u-math'] and f'F{i:04d}' not in excluded}
