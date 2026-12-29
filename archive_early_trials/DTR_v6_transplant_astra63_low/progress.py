from core import *
from collections import Counter
p=ROOT/{20:'pilot',50:'main50',150:'formal'}[int(sys.argv[1]) if len(sys.argv)>1 else 50]
a=[read(f) for f in p.glob('*/*/*.reply')]
s=[read(f) for f in p.glob('*/prefix/snapshot.json')]
print(len(a),'replies',Counter(x['finish'] for x in a),round(sum(x['usage']['completion_tokens'] for x in a)/max(len(a),1)),Counter(read(f)['status'] for f in p.glob('*/*/*.try*')))
print(len(s),'screened',sum(not x['solved'] for x in s),'eligible',len(list(p.glob('*/T*/r5.json'))),'arms')
print('notes',Counter(k for x in s if not x['solved'] for k,v in x['notes'].items() if v))
if (p/'plan.json').exists():
    for arm in read(p/'plan.json')['arms']:
        print(arm,len(list(p.glob(f'*/{arm}/r5.json'))),'complete')
