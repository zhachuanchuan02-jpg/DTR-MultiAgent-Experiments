"""No live transport. Use the local Lean worker, sealed prefixes and synthetic inputs."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import datetime
import pilot_v8_v2 as p
from pilot_v8_v2 import t6, v, ROOT
from quota_v8_v2 import weekly


def lean_checks(w):
    q = v.seal(dict(binders='(P Q : Prop) (h : P → Q)', args=['P','Q','h'],
                    opens='', goal='P → Q', assignment=dict(roles=[1,2,3,4])))
    for body in ('sorry', 'admit', 'exact by sorry', 'exact by admit', 'evalFoo', 'axiom', 'exact by axiom'):
        assert not w.verify(q, body)['ok']
    assert w.verify(q, 'exact h')['ok']
    assert not w.raw(dict(v.prepare(q, 'skip'), items=[
        dict(name='DtrGoal', binders=q['binders'], goal=q['goal'], body='  sorry')]))['ok']
    print('PASS v7 safety and kernel placeholder rejection', flush=True)
    for body in ('first | exact h | sorry', 'first\n  | assumption\n  | /- x -/ sorry'):
        assert p.skeleton(w, q, body, {})[1] == 'fallback'
    for body in ('sorry', 'skip\nsorry', 'change (∀ _ : P, Q)\nsorry'):
        result = p.skeleton(w, q, body, {})
        assert result[1] == 'zero', (body, result)
    code = 'intro hf -- hidden\n/- hidden /- nested -/ hidden -/\nsorry'
    sk, why = p.skeleton(w, q, code, {})
    assert sk and '⊢ Q' in sk['target'], (sk, why)
    sk.update(seat=1)
    prev = [({}, t6.blank(), t6.new_card(i, '', None, None)) for i in t6.SEATS]
    prompt = p.request(q, 4, 2, prev, {}, [], [sk])[0]['prompt']
    assert all(x not in prompt for x in ['hidden','nested','/-','-/','--'])
    print('PASS fallback, zero, nested and line comments, dispatch', flush=True)
    vis = {}
    for fid, goal, proof in [('L42','P → Q','exact h'), ('L43','True','trivial')]:
        f = w.verify(q, proof, side=(fid,goal))
        assert f['ok'], f
        vis[fid] = dict(f, id=fid)
    assert not w.verify(q, 'intro hf\nexact L42', vis)['ok']
    winner = w.verify(q, 'intro hf\nexact L42 hf', vis)
    assert winner['ok'] and p.direct(winner) == ['L42'], winner
    assert p.fills(w,q,sk,'L42',vis) == 'apply_assumption'
    assert not p.fills(w,q,sk,'L43',vis)
    unused = w.verify(q,'intro hf\nfirst | exact h hf | exact L42 hf',vis)
    assert unused['ok'] and unused['lexical']==['L42'] and not p.direct(unused)
    assert w.verify(q,"intro hf\n(refine' L42 _ <;> assumption)",vis)['ok']
    print('PASS parameterized FACT, unrelated negative, direct constants', flush=True)


    dep, why = p.skeleton(w,q,'have a := L43\nintro hf\nsorry',vis)
    assert dep, why
    assert p.continued(sk['code'],'intro hf\nexact L42 hf') == (True,True)
    assert p.continued('have a : True := by trivial\nhave b : P := by sorry',
                       'have x : True := by trivial\nhave y : P := by assumption') == (False,True)
    print('PASS visible dependencies and continuation',flush=True)


def quota_checks():
    from quota_v8_v2 import Guard
    with TemporaryDirectory(dir=ROOT) as tmp:
        root = Path(tmp)
        path = root/'quota7d.json'
        now = int(datetime.datetime.now().timestamp())
        def sample(age, used):
            path.write_text(json.dumps(dict(window_minutes=10080,used_percent=used,timestamp=now-age)))
        def check():
            return weekly(now,root,[path])
        def blocked(fn):
            try: fn()
            except ValueError: return
            raise AssertionError('expected stop')
        blocked(check)
        sample(21600,84.99)
        assert check()==84.99
        for age,used in [(21601,1),(-1,1),(0,85),(0,99),(0,None)]:
            sample(age,used)
            blocked(check)
        sample(50,12)
        log=root/'2026/12/26/session.jsonl'
        log.parent.mkdir(parents=True)
        log.write_text(json.dumps(dict(timestamp=datetime.datetime.fromtimestamp(now,datetime.timezone.utc).isoformat(),
            payload=dict(rate_limits=dict(secondary=dict(window_minutes=10080,used_percent=85))))))
        blocked(check)
        guard=Guard()
        with patch('quota_v8_v2.weekly',side_effect=check):
            blocked(guard.reserve)
            sample(0,1)
            blocked(guard.reserve)
    print('PASS quota file, session, freshness, hard stop and latch',flush=True)


def alignment():
    suffix = (
        '\n\nException to No sorry: if you cannot complete the original PROOF, you may leave '
        'at most one sorry in a strictly simpler intermediate have or suffices subgoal '
        '(never on the original goal or as a first ... | sorry fallback), but only complete '
        'PROOF and FACT entries with zero sorry pass.')
    entries=list(p.cohort())
    assert len(entries)==30
    for q,snap,r2 in entries:
        for i in t6.SEATS:
            expected=t6.request_data(q,t6.FACT_ONLY,3,i,[],snap,r2)
            expected[0]['prompt'] += suffix
            assert p.request(q,3,i,[],snap,r2,[])[:5]==expected
    prev=[({},t6.blank(),t6.new_card(i,'tip'+str(i),None,None)) for i in t6.SEATS]
    assert 'tip1' in p.request(q,3,1,[],snap,prev,[])[4]['tip']
    for r in (4,5):
        data=p.request(q,r,2,prev,snap,r2,[])[0]
        base=t6.request_data(q,t6.FACT_ONLY,r,2,prev,snap,r2)[0]['prompt']
        assert data['prompt']==base+(suffix if r==4 else '')
        if r==5:
            assert suffix not in data['prompt']
        assert data['peers']==[3,4] and 'tip3' in data['prompt']
    prev[0][2]['facts']['L31']=dict(id='L31',goal='True')
    data=p.request(q,4,2,prev,snap,r2,[])[0]
    assert data['peers']==[1,3,4] and 'tip1' not in data['prompt'] and 'L31' in data['visible']
    print('PASS 30 sealed prefixes, T6 prompts and seat 1 policy',flush=True)


def replay(w):
    import run_t8_v2_pilot as runner
    from concurrent.futures import ThreadPoolExecutor
    from core import canonical,sha,put
    from quota_v8_v2 import Guard
    q = v.seal(dict(binders='(P Q : Prop) (h : P → Q)', args=['P','Q','h'],
                    opens='', goal='P → Q', assignment=dict(roles=[1,2,3,4])))
    prev=[({},t6.blank(),t6.new_card(i,'',None,None)) for i in t6.SEATS]
    with TemporaryDirectory(dir=ROOT) as tmp, ThreadPoolExecutor(4) as net:
        for win in (True,False):
            folder=Path(tmp)/str(win)
            entry=(q,{},prev)
            # Seed cached responses, exercising resume without even a mock online turn.
            for r in range(3,4 if win else 6):
                for i in t6.SEATS:
                    data=p.request(q,r,i,[] if r==3 else prior,{},prev,[])[0]
                    digest=sha(canonical(dict(messages=[dict(role='user',content=data['prompt'])],**t6.PARAM)))
                    resp=dict(request_sha=digest,content='PROOF\n'+('exact h' if win else 'admit'),
                              finish='stop',usage=dict(total_tokens=1))
                    put(folder/f'r{r}s{i}.reply',resp)
                prior=[runner.evaluate(w,q,r,i,p.request(q,r,i,[] if r==3 else prior,{},prev,[]),
                       p.read(folder/f'r{r}s{i}.reply')) for i in t6.SEATS]
            for _ in range(2):
                assert runner.run_one(w,net,Guard(),entry,folder)==(3 if win else None)
            assert len(list(folder.glob('*.input')))==(4 if win else 12)
    print('PASS cached resume, first-win stop, 12-slot cap',flush=True)


if __name__ == '__main__':
    import signal
    def timeout(*args):
        raise TimeoutError('offline suite timeout')
    signal.signal(signal.SIGALRM,timeout)
    signal.alarm(300)
    with patch.object(p.transport, 'invoke', side_effect=AssertionError('offline')) as invoke:
        alignment()
        quota_checks()
        print(v.lean_version(), flush=True)
        with v.Worker() as worker:
            lean_checks(worker)
            replay(worker)
        invoke.assert_not_called()
    signal.alarm(0)
    print('ALL PASS')
