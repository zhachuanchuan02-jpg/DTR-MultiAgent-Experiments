"""No live transport. Tests exercise the same seat, verifier and search as the CLI."""
import json
import tempfile
from pathlib import Path
from unittest.mock import patch
import itertools

import run_v9_interactive as x
import mathlib_search as m
import report_v9_interactive as report
from collections import Counter

p=x.p
batch=x.cohort()
q=p.v.seal(dict(goal='True ∧ True',binders='',opens='',args=[],id='offline',
                assignment=dict(roles=[1,2,3,4])))
bad='exact Nat.noSuchMathlibEntry987'
good='exact ⟨True.intro, True.intro⟩'


def prompts():
    assert len(batch)==10
    for target,snap,r2 in batch:
        assert len(r2)==4 and not snap['solved']
        for r,i in itertools.product((3,4,5),range(1,5)):
            left,right=[x.request(target,a,r,i,r2,snap,r2,[]) for a in x.ARMS]
            assert left[1:]==right[1:]
            assert 'Exception to No sorry' not in left[0]['prompt']
            assert ('Exception to No sorry' in right[0]['prompt'])==(r<5)
            assert (left[0]==right[0])==(r==5)
            if r>=4 and i!=1:
                assert (1 in left[0]['peers'])==bool(r2[0][2]['facts'])
                _,peers,_=x.t6.state(x.t6.FACT_ONLY,r,i,r2,snap,r2)
                assert all(not c['tip'] for c in peers if c['seat']==1)
    print('PASS 10 sealed prefixes and paired prompts')


def search():
    hits=m.search_mathlib('Nat.Prime',q,30)
    assert 0<len(hits)<=10 and any('Nat.Prime' in s and ' : ' in s for s in hits)
    print('PASS real signature',hits[0][:110])
    rows=m.rows()
    # Positive controls: identify real declarations before testing the public API.
    protected={}
    goals={m.norm(t['goal']):t for t,_,_ in batch}
    hashes={t['type_hash']:t for t,_,_ in batch}
    for _,n,k,ty,h in rows:
        compact=m.norm(ty)
        target=hashes.get(h) or next((t for g,t in goals.items() if g in compact),None)
        if target:
            protected[target['id']]=(target,n,k,ty,h)
    assert len(protected)==10,len(protected)
    for target,n,k,ty,h in protected.values():
        assert not m.allowed(n,k,ty,h,target)
        assert all(n not in s and m.norm(target['goal']) not in m.norm(s)
                   for s in m.search_mathlib(n,target))
    print('PASS blocked real target declarations',len(protected))
    assert not m.allowed('Demo','theorem','∀ (a : ℕ), (True ∧ (True))','123',q)
    assert not m.allowed('Demo','theorem','False','123',dict(q,type_hash='123'))
    assert not m.allowed('Demo','theorem','False','123',dict(q,decl_sha=x.sha('Demo')))
    for token in ('sorry','axiom','admit'):
        assert not m.allowed('Demo','theorem',token,'123',q)


def guards(tmp):
    assert '--ephemeral' not in x.CMD and 'gpt-6.3-astra' in x.CMD
    assert 'model_reasoning_effort=low' in x.CMD
    assert (x.quota.WINDOW,x.SECONDS,x.TURNS)==(21600,300,4)
    path=tmp/'sessions/2026/12/27/a.jsonl'
    path.parent.mkdir(parents=True)
    for age,value,ok in [(21600,84.99,True),(21601,0,False),(0,85,False),(0,99,False)]:
        path.write_text(json.dumps(dict(timestamp=100000-age,payload=dict(rate_limits=dict(
            secondary=dict(window_minutes=10080,used_percent=value))))))
        try:
            assert x.quota.weekly(100000,tmp/'sessions',[])==value
            assert ok
        except ValueError:
            assert not ok
    guard=x.quota.Guard()
    with patch.object(x.quota,'weekly',side_effect=ValueError('quota')) as probe:
        for _ in range(2):
            try:
                guard.reserve()
                assert False
            except ValueError:
                pass
        assert probe.call_count==1
    print('PASS transport, rolling freshness and latched 85% stop')


def replay(w,tmp):
    """Run both arms offline through checkpointing, dispatch and report aggregation."""
    board=[[{},x.t6.blank(),x.t6.new_card(i,'',None,None)] for i in range(1,5)]
    snap={'solved':False}
    calls=[]
    def respond(prompt,*args):
        calls.append(prompt)
        a=dict(action='submit')
        if 'Seat 1, round 3' in prompt and 'Exception to No sorry' in prompt:
            a.update(proof='have h0 : True := by trivial\nhave h : True := by sorry\nexact ⟨h,h⟩')
        if 'Seat 2, round 4' in prompt and 'Hole context and goal' in prompt:
            a.update(fact_goal='True → True',fact_body='exact id')
        if 'Seat 1, round 5' in prompt:
            a.update(proof=good)
        return json.dumps(a),dict(completion_tokens=20)
    with patch.object(p,'OUT',tmp/'run'),patch.object(x,'transport',side_effect=respond):
        for arm in x.ARMS:
            calls.clear()
            for _ in range(2):
                x.run_arm(w,None,(q,snap,board),arm)
            assert len(calls)==9
            counts=Counter()
            assert report.events(p.OUT/q['id']/arm,True,snap,counts)=='胜 r5'
            assert counts['dispatch']==(3 if arm==x.ARMS[1] else 0)
            assert counts['fills']==int(arm==x.ARMS[1])
            assert counts['args']==counts['fills']
    print('PASS paired round logs, immediate stop, resume and report')


def exercise(w,tmp):
    arm=x.ARMS[0]
    ctx=x.request(q,arm,3,2,[],{},[],[])
    def simulate(name,actions):
        seq=iter(actions)
        def send(prompt,*args):
            return json.dumps(next(seq)),dict(completion_tokens=15)
        path=tmp/(name+'.json')
        item=x.seat(w,None,q,arm,3,2,ctx,path,send)
        assert x.seat(w,None,q,arm,3,2,ctx,path,send)[0]==item[0]
        return item[0],x.read(path)['body']['turns']
    def proof(body):
        return dict(action='check',kind='proof',body=body)
    e,turns=simulate('repair',[dict(action='search',query='Nat.Prime'),proof(bad),proof(good)])
    msg=turns[1]['feedback']['error']
    print('Lean',msg.strip())
    assert 'Unknown constant' in msg and 'Nat.noSuchMathlibEntry987' in msg
    assert e['verified'] and turns[-1]['feedback']=={'ok':True} and len(turns)==3
    assert simulate('submit',[dict(action='submit',proof=good)])[0]['verified']
    for token in ['sorry','admit','axiom','exact True.intro -- sorry']:
        assert not simulate('reject'+str(len(token))+token[:1],[dict(action='submit',proof=token)])[0]['verified']
    assert not x.check(w,q,dict(proof('trivial'),goal='True'),{},'L32')['ok']
    assert x.check(w,q,dict(action='check',kind='fact',goal='True',body='trivial'),{},'L32')['ok']
    print('PASS real check repair, submit, placeholder rejection and resume')
    for body,reason in [('first | trivial | sorry','fallback'),('sorry','zero')]:
        assert p.skeleton(w,q,body,{})[1]==reason
    sk,status=p.skeleton(w,q,'have h0 : True := by trivial\nhave h : True := by sorry\nexact ⟨h,h⟩',{})
    assert status=='valid',status
    sk['seat']=1
    # Independent miniature board in the same target universe.
    board=[[{},x.t6.blank(),x.t6.new_card(i,'',None,None)] for i in range(1,5)]
    ctx8=x.request(q,x.ARMS[1],4,2,board,{},[],[sk])
    assert ctx8[-1]==sk
    e,*_=x.finish(w,q,4,2,ctx8,dict(fact_goal='True → True',fact_body='exact id'),
                  dict(status='submit'),x.ARMS[1])
    assert e['fills'],e
    assert p.continued(sk['code'],sk['code'].replace('sorry','trivial'))==(True,True)
    print('PASS real skeleton, dispatch, semantic FACT fill and continuation',e['fills'])


if __name__=='__main__':
    print(x.v.lean_version(),flush=True)
    prompts()
    with tempfile.TemporaryDirectory(dir=p.ROOT) as d, patch.object(x,'transport',side_effect=AssertionError):
        guards(Path(d))
        with x.Worker() as w:
            exercise(w,Path(d))
            replay(w,Path(d))
        search()
    print('ALL PASS')
