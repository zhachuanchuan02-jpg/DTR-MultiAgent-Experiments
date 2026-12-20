"""Deterministic offline failure injection. No HTTP. Scratch ledger deleted on exit."""
import sys,tempfile
from pathlib import Path
from unittest.mock import patch
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import budget,team,desk
from common import *
from threading import Lock
from collections import Counter
def test():
    tmp=ROOT/'tests'
    with tempfile.TemporaryDirectory(dir=tmp) as t,patch.object(budget,'LOG',Path(t)),patch.object(budget,'STEP',Path(t)/'calls'),patch.object(budget.time,'sleep',lambda n:None),patch.object(desk,'request',side_effect=AssertionError('network disabled')):
        plan=read(ROOT/'data/gate1_plan.json')
        q=read(ROOT/'data/calibration.json')[0]
        headers=[team.fixed_request(q,1,i,team.blank(),[],[],plan['options'])[0] for i in range(1,5)]
        count=Counter();attempt=Counter();guard=Lock()
        def mock_cost(label):
            r=dict(label=label,success_calls=count['ok'],total_calls=count['attempted'],used=str(.01*count['ok']),delta=str(.01*count['ok']),input_tokens=10*count['ok'],output_tokens=count['ok'],cache_read_tokens=0)
            append(Path(t)/'billing.jsonl',r)
            return r
        def mock_send(p):
            with guard:
                k=p['seed']
                attempt[k]+=1;count['attempted']+=1
                if k==headers[2]['seed'] and attempt[k]==1:
                    return dict(valid=False,http=429,failure='injected throttling')
                count['ok']+=1
                return dict(valid=True,model='step-5',usage=dict(completion_tokens=1),content='offline fixture')
        mock_cost('Gate1_guard_baseline')
        client=budget.Guard(4);client.plan=plan
        with patch.object(desk,'cost',mock_cost),patch.object(budget,'send',mock_send):
            group=client.batch(q,'prefix',1,headers)
            assert sorted(attempt.values())==[1,1,1,2] and count['attempted']==5 and count['ok']==4
            assert len(group)==4 and all(x['valid'] for x in group)
            assert len(rows(Path(t)/'failed.jsonl'))==1
            assert group==client.batch(q,'prefix',1,headers) and count['attempted']==5
            for other,arm,r in [(read(ROOT/'data/held_out.json')[0],'prefix',1),(q,'on1',1),(q,'prefix',4)]:
                try:client.batch(other,arm,r,headers)
                except ValueError:pass
                else:raise AssertionError('scope guard failed')
            assert count['attempted']==5
            r=mock_cost('test_lag');r['success_calls']+=1
            try:budget.check_ledger(r,headers)
            except ValueError:pass
            else:raise AssertionError('external intervention not detected')
            s=mock_cost('plateau');s['delta']='34.9999'
            try:budget.reserve(s,headers)
            except ValueError:pass
            else:raise AssertionError('cost cap failure')
        print('PASS no network, only throttled seat retried, no duplicate send, holdout excluded, treatment and charge caps checked')
if __name__=='__main__':test()
