"""OFFLINE fixtures only, separate temporary root, no provider traffic."""
import sys,tempfile,collections
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import team,budget
from common import *
from verifier import seal
from unittest.mock import patch
def rejects(fn):
    try:fn()
    except (ValueError,RuntimeError):return True
    raise AssertionError('expected rejection')
class Offline:
    def __init__(self):self.requests={}
    def verify(self,*a,**kw):return dict(ok=False,error='fixture')
    def batch(self,q,arm,r,requests):
        self.requests[arm,r]=requests
        return [dict(request_sha=sha(x),content=f"TIP\n{sha(x)[:12]}\nNOTE\nprivate-{i}\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\nexact False.elim",finish='stop') for i,x in enumerate(requests)]
def test():
    q=seal(dict(id='unit',binders='(x : ℕ)',goal='x=0',args=['x']))
    m=Offline();conf=dict(effort='low',seed=True,max_tokens=2048)
    with tempfile.TemporaryDirectory(dir=ROOT/'tests') as tmp,patch.object(team,'ROOT',Path(tmp)):
        a=team.run(q,'prefix',m,m,conf)
        runs={k:team.run(q,k,m,m) for k in budget.ARMS[1:]}
        assert len({d['origin'] for d in runs.values()}|{a['origin']})==1
        assert all(len(d['events'])==12 for d in runs.values())
        assert runs['placebo']['events']==runs['on0']['events']
        for t in (1,2,3):
            for i,p in enumerate(m.requests['off2',t],1):
                assert p==m.requests['off4' if i in team.mask2(q) else 'off0',t][i-1]
                assert 'New messages from other seats\nempty' in p['messages'][1]['content']
                if t==1:
                    assert p==m.requests['on2',t][i-1]
                    assert ('private-' not in p['messages'][1]['content'])==(i in team.mask2(q))
            for p in m.requests['on2',t]:
                if t>1:assert 'New messages from other seats\nempty' not in p['messages'][1]['content']
        assert len(set(sha(p) for p in m.requests['on4',1])&set(sha(p) for p in m.requests['on0',1]))==0
        h=team.frozen_path(q).with_suffix('.sha256');h.chmod(0o600);h.write_text('bad')
        assert rejects(lambda:team.load_frozen(q))
        assert team.parse('PROOF\n  have h := x\n  exact h\n')['proof']=='have h := x\nexact h'
        assert team.parse('TIP: public\nNOTE: private\nPROOF: rfl')['proof']=='rfl'
        req=m.requests['on0',1]
        budget.reserve({'delta':'30'},req)
        for delta in ('32.50','33.1','34.99','-0.5'):assert rejects(lambda:budget.reserve({'delta':delta},req))
        assert rejects(lambda:budget.upper({**req[0],'max_tokens':2049}))
        assert rejects(lambda:budget.upper({**req[0],'model':'other'}))
        assert rejects(lambda:budget.Guard(5))
        assert all('authorization' not in canonical(p).lower() for p in req)
        assert rejects(lambda:budget.sanitized(budget.desk.config()))
        assert rejects(lambda:budget.sanitized('Bearer '+'X'*30))
    print('PASS offline-only: consistency, visibility, frozen hash, full quota, parser, cost/credential/config guards')
if __name__=='__main__': test()
