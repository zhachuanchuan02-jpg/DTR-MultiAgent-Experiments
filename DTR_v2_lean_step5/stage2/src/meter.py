"""Read-only reconciliation of immediate token counters vs delayed CNY debits."""
from common import *
from decimal import Decimal
from collections import Counter,defaultdict
from datetime import datetime
LOG=ROOT/'logs'
def collect():
    files=sorted((LOG/'calls').glob('*/*/*.json'))
    a=[]
    for p in files:
        x=read(p);u=x['usage'];q=p.parent.parent.name;arm=p.parent.name;r,i=map(int,p.stem.split('.'))
        require(x['model']=='step-5' and x['request_sha']==sha(x['request']),'request integrity')
        z=u.get('cached_tokens',0)
        ceiling=4096
        require(u['total_tokens']==u['prompt_tokens']+u['completion_tokens'] and
                u['completion_tokens']<=x['request']['max_tokens']==ceiling,'token mismatch')
        a.append(dict(q=q,arm=arm,round=r if arm=='prefix' else r+3,seat=i,start=x['utc_start'],end=x['utc_end'],latency_s=x['latency_s'],batch=x['batch'],finish=x['finish'],input=u['prompt_tokens']-z,cache=z,output=u['completion_tokens'],reasoning=u.get('reasoning_tokens',0),tokens=u['total_tokens'],req_sha=x['request_sha']))
    return sorted(a,key=lambda x:x['end'])
def getchanges():
    bills=rows(LOG/'billing.jsonl')
    b=next(x for x in bills if x['label']=='Stage2_start')
    split=next((a for a in bills if Decimal(a['delta'])>0),None)
    require(split and split['label']=='M101.prefix.r1.s1.try0.post' and Decimal(split['delta'])==Decimal('.0235') and split['success_calls']==b['success_calls']+1,'cannot identify prior carry')
    b=dict(b,used=split['used'])
    prev=Decimal('0');incr=[]
    for r in bills[bills.index(split):]:
        v=Decimal(r['used'])-Decimal(b['used'])
        if v!=prev:
            incr.append(dict(t=r['utc'],label=r['label'],calls=r['success_calls']-b['success_calls'],delta=float(v),change=float(v-prev)))
            prev=v
    return incr,b,bills[-1]
def counters(a,b,last):
    return {k:last[k]-b[k]-sum(x[c] for x in a) for k,c in [('total_tokens','tokens'),('output_tokens','output'),('input_tokens','input'),('cache_read_tokens','cache'),('reasoning_tokens','reasoning')]}
