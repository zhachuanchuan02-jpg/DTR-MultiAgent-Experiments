"""Pure offline transport replay, bound to isolated temp paths."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import limits,desk,budget,pilot,team,tempfile
from limits import *
from unittest.mock import patch
from collections import Counter
from threading import Lock
def run():
    qs,plan=pilot.selected(); q=qs[0]
    headers=[team.fixed_request(q,1,i,team.blank(),[],[],plan['options'])[0] for i in range(1,5)]
    for target in qs:
        for r in range(1,7):
            for i in range(1,5):
                job=team.fixed_request(target,r,i,team.blank(),[],[],plan['options'])[0]
                assert (team.R3_RULE in job['messages'][1]['content'])==(r==3)
                assert upper(job)>=D('.55')
    with tempfile.TemporaryDirectory(dir=ROOT/'tests') as t,patch.object(budget,'LOG',Path(t)),patch.object(budget,'STEP',Path(t)/'calls'),patch.object(limits,'LOG',Path(t)),patch.object(limits,'STEP',Path(t)/'calls'),patch.object(budget.time,'sleep',lambda n:None),patch.object(desk,'request',side_effect=AssertionError('network disabled')):
        c=Counter();att=Counter();guard=Lock()
        def meter(label):
            x=c['ok']
            r=dict(label=label,utc=utctime(),currency='CNY',success_calls=x,total_calls=c['attempts'],failed_calls=c['attempts']-x,used=str(OPEN+D('.01')*x),delta=str(D('.01')*x),input_tokens=1000*x,output_tokens=200*x,cache_read_tokens=0)
            append(Path(t)/'billing.jsonl',r)
            return r
        def simulate(p):
            with guard:
                i=p['seed'];att[i]+=1;c['attempts']+=1
                if i==headers[2]['seed'] and att[i]==1:return dict(valid=False,http=503,failure='fixture')
                c['ok']+=1
                return dict(valid=True,model='step-5',usage=dict(completion_tokens=200),content='fixture')
        meter('Gate1_5_start');client=budget.Guard(4);client.plan=plan
        with patch.object(desk,'cost',meter),patch.object(budget,'send',simulate):
            v=client.batch(q,'prefix',1,headers)
            assert v==client.batch(q,'prefix',1,headers) and sorted(att.values())==[1,1,1,2] and c['ok']==4 and c['attempts']==5
            for m,a,r in [(read(ROOT.parent/'data/held_out.json')[0],'prefix',1),(q,'placebo',1),(q,'on1',1),(q,'prefix',4)]:
                try:client.batch(m,a,r,headers)
                except ValueError:pass
                else:raise AssertionError('scope')
            assert c['attempts']==5
            with patch.object(limits,'GATE',ROOT.parent/'GATE1_CLOSED'):
                try:client.batch(q,'prefix',1,headers)
                except ValueError:pass
                else:raise AssertionError('closed')
        st=inspect(rows(Path(t)/'billing.jsonl'))
        for update,new in [({'high':SOFT},False),({'estimate':D('18')},True),({'exposure':D('18')},False),({'project':D('34')},False)]:
            try:next_ok(dict(st,**update),headers,new)
            except BudgetStop:pass
            else:raise AssertionError('budget')
        for field,val in [('max_tokens',4097),('model','other'),('temperature',.1),('reasoning_effort','medium')]:
            try:upper(dict(headers[0],**{field:val}))
            except ValueError:pass
            else:raise AssertionError('option scope')
    put(ROOT/'analysis/preflight.json',dict(offline=True,approved_cases=192,isolated_retry=True,heldout_rejected=True,unauthorized_arm_rejected=True,lock_test=True,budget_limits=True,ok=True,utc=utctime()))
    print('offline self-test ok')
if __name__=='__main__':run()
