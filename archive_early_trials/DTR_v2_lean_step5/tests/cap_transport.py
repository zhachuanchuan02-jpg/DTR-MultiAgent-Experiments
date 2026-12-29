"""Offline instrumentation validation only. Does not read or write the paid ledger."""
from pathlib import Path
import sys,tempfile
from unittest.mock import patch
from threading import Lock
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import budget,desk,cap_probe as cap
from common import *
def fail(fn):
    try:fn()
    except (ValueError,KeyError):return
    raise AssertionError('rejection missed')
def test():
    if not __debug__:raise RuntimeError('assertions required')
    p=cap.load()
    qs={q['id']:q for q in cap.selected()[0]}
    probe=read(ROOT/'data/held_out.json')[0]
    fail(lambda:cap.verify_jobs(probe,'cap_low',p,False))
    i,c=p['order'][0]
    fail(lambda:cap.verify_jobs(qs[i],'cap_high',p,False))
    jobs=cap.verify_jobs(qs[i],c,p,False)
    original=jobs[0][0]
    fail(lambda:budget.upper(original))
    lock=Lock();counts=Counter();trips=Counter()
    with tempfile.TemporaryDirectory(dir=ROOT/'tests') as t,patch.object(cap,'STEP',Path(t)/'calls'),patch.object(cap,'LOG',Path(t)),patch.object(budget,'wait_window',lambda _:None),patch.object(desk,'request',side_effect=AssertionError('disabled')),patch.object(cap.time,'sleep',lambda s:None):
        def cost(label):
            n=counts['completed']
            rec=dict(label=label,currency='CNY',success_calls=n,used=f'{n/100:.4f}',delta=f'{n/100:.4f}',input_tokens=n*32,cache_read_tokens=0,output_tokens=n)
            append(Path(t)/'billing.jsonl',rec)
            return rec
        def send(payload):
            with lock:
                key=sha(payload)
                trips[key]+=1
                if counts['throttled']==0 and key==sha(jobs[1][0]):
                    counts['throttled']+=1
                    return dict(valid=False,http=503,failure='offline')
                counts['completed']+=1
                return dict(valid=True,model='step-5',usage=dict(completion_tokens=1),content='offline')
        b=cost('Gate1_guard_baseline')
        cap.reservation(b,4,0,0)
        fail(lambda:cap.reservation(dict(b,delta='35'),4,0,0))
        fail(lambda:cap.reservation(dict(b,success_calls=1),4,0,0))
        altered=cap.verify_jobs(qs[i],c,p,False);altered[0][0]['messages'][1]['content']+='x'
        with patch.object(desk,'cost',cost),patch.object(budget,'send',send):
            fail(lambda:cap.transmit(qs[i],c,p,altered,0))
            assert not trips
            for i,c in p['order']:
                q=qs[i];work=cap.verify_jobs(q,c,p,False)
                a=cap.transmit(q,c,p,work,0)
                assert a==cap.transmit(q,c,p,work,0)
            assert len(trips)==24 and sum(trips.values())==25 and counts['completed']==24
            fail(lambda:cap.reservation(cost('final'),1,0,24))
        print('PASS offline 24 restricted payloads, no foreign tasks, cap and retry safeguards, no repeated responses')
if __name__=='__main__':test()
