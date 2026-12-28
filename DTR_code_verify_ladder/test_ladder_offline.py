"""Only trusted synthetic inputs. No Seatbelt, model calls or real private data."""
import json
import tempfile
import zipfile
from pathlib import Path
from unittest.mock import patch
import common
import ladder
import eval_ladder as blind
import report_ladder as report
import run_verify_ladder as runner
import quota
import transport


def rejects(fn, *args):
    try:
        fn(*args)
    except RuntimeError:
        return
    raise AssertionError('expected refusal')


def local_pytest(w, args, **kw):
    assert kw.pop('secure') is True
    return common.pytest(w, args, secure=False, **kw)


def checks(root):
    test = 'def test_bug():\n    assert 1 == 2\n'
    for src, ok in [(test,True), ('def test_x(:',False),
                    ('from math import missing',False), ('import missing_xyz_012',False),
                    ('def test_x(): pass',False),
                    ('def test_x(): raise ValueError("AssertionError")',False),
                    ('def test_x(): raise ImportError()',False)]:
        with tempfile.TemporaryDirectory(dir=root) as tmp:
            w = Path(tmp)
            (w/ladder.REPRO).write_text(src)
            assert ladder.verified(ladder.checked(w,[ladder.REPRO])) == ok
    ref = {'x::a':'passed','x::b':'skipped'}
    good = dict(rc=0,nodes={'x::a':'passed'},collected=sorted(ref),intact=True)
    assert ladder.exact_pass(good,ref)
    for change in [dict(nodes={'x::c':'passed'}), dict(collected=['x::a']),dict(intact=False)]:
        assert not ladder.exact_pass(dict(good,**change),ref)
    (root/'tests').mkdir()
    p = root/'tests/test_change.py'
    p.write_text('def test_change():\n    open(__file__,"a").write("#")\n')
    r = ladder.checked(root,['tests/test_change.py'])
    assert r['rc']==0 and not r['intact']
    rejects(common.guard, common.LIMIT-common.guard())
    quota.enforce(0,84.99,21599)
    for used,now in [(85,1),(84,21600),(None,0)]:
        rejects(quota.enforce,0,used,now)
    assert '--ephemeral' not in Path('transport.py').read_text()
    assert transport.MODEL=='gpt-6.3-astra' and 'model_reasoning_effort=low' in transport.COMMAND
    assert report.paired(0,0)==1 and report.paired(6,0)==.03125 and report.paired(1,4)==.375


def synthetic(root):
    t = dict(id='toy',title='fix f',files=['src/lib.py'],visible=['tests/test_old.py'],regression=[])
    files = {'src/lib.py':'def f(x): return x\n'}
    old = 'from lib import f\ndef test_old(): assert f(0)==0\n'
    repro = 'from lib import f\ndef test_bug(): assert f(1)==2\n'
    with zipfile.ZipFile(root/'toy.zip','w') as z:
        z.writestr('src/lib.py',files['src/lib.py'])
        z.writestr(t['visible'][0],old)
    def unpack(task,w):
        with zipfile.ZipFile(root/'toy.zip') as z:
            z.extractall(w)
    with patch.object(ladder,'unpack',unpack),patch.object(runner,'gate',return_value=500):
        ref = ladder.trial(t)['nodes']
        def action(x):
            return dict(action='submit',edits=[dict(file='src/lib.py',old='return x',new='return '+x)])
        replies = [dict(action='repro',code='def test_bad(): pass'),dict(action='repro',code=repro),action('x*3')]
        with patch.object(transport,'turn',side_effect=[(a,10) for a in replies]) as turn:
            senior = runner.seat(t,files,'senior',None,ref,0)
        assert senior['runs']==4 and senior['tokens']==30 and senior['repro_verified']
        assert senior['loose_pass'] and not senior['strict_pass'] and 'assert' in senior['repro_trace']
        assert '1 passed' in str(turn.call_args_list[1].args[0])
        senior['TIP']='NEVER_SHARE'
        for arm in ladder.ARMS:
            msg = runner.prompt(t,files,arm,senior)
            assert 'NEVER_SHARE' not in json.dumps(msg)
            if arm=='C_none':
                assert 'assets' not in msg
            if arm=='C_loose':
                assert set(msg['assets'])=={'diff','visible_output'} and 'repro_test.py' not in str(msg)
            if arm=='C_strict':
                assert set(msg['assets'])=={'repro_test','repro_trace'} and 'x*3' not in str(msg)
            assert not runner.handoff(arm,dict(senior,loose_pass=False,repro_verified=False))
        assert runner.handoff('C_strict',dict(senior,strict_pass=True))['diff']==senior['diff']
        again = dict(action('x*3'),action='test')
        with patch.object(transport,'turn',return_value=(again,100)), patch.object(
                runner,'trial',return_value=dict(rc=1,out='failed')):
            exhausted = runner.seat(t,files,'C_none',senior,ref,0)
            assert exhausted['runs']==8 and exhausted['tokens']==800
        with patch.object(transport,'turn',return_value=(again,6001)):
            discarded = runner.seat(t,files,'C_none',senior,ref,0)
            assert discarded['runs']==0 and not discarded['diff']
        batch = root/'batch'
        def fake_seat(task, src, arm, prev, baseline, start):
            return senior if arm=='senior' else dict(source=ladder.digest(prev),diff='')
        with patch.object(runner,'RUN',batch), patch.object(
                runner,'seat',side_effect=fake_seat) as seats, patch.object(
                runner.zipfile,'ZipFile',return_value=zipfile.ZipFile(root/'toy.zip')) as archive:
            baseline = dict(nodes=ref,collected=sorted(ref),intact=True,rc=0)
            with patch.object(runner,'trial',return_value=baseline):
                runner.live([dict(t,old_passed=1)],False)
                assert seats.call_count==4
                runner.live([dict(t,old_passed=1)],True)
                assert seats.call_count==4
                rejects(runner.live,[dict(t,old_passed=1)],False)
        run = root/'run'
        private = root/'synthetic'
        d = private/'toy'
        common.save(run/'plan.json',dict(count=1,pool=ladder.digest([t])))
        common.save(run/'toy/senior.json',senior)
        for arm,x in zip(ladder.ARMS,['x+1','x*3','x*2']):
            common.save(run/'toy'/(arm+'.json'),dict(source=ladder.digest(senior),diff=runner.patch(action(x),files)))
        common.save(d/'expected.json',dict(old=ref,gold={'tests/test_new.py::test_bug':'passed'}))
        common.save(d/'nodes.json',['tests/test_new.py'])
        (d/'test.patch').write_text('--- /dev/null\n+++ b/tests/test_new.py\n@@ -0,0 +1,2 @@\n+from lib import f\n+def test_bug(): assert f(1)==2\n')
        original = blind.evaluate
        def evaluate(*args):
            assert (run/'frozen.json').exists()
            return original(*args)
        with patch.object(blind,'evaluate',evaluate):
            blind.main([t],run,private)
        scores = common.load(run/'scores.json')['scores']['toy']
        assert scores['C_strict']['regression'] and not scores['C_none']['visible']
        assert scores['senior']['visible'] and not scores['senior']['regression']
        with patch('builtins.print'):
            report.main(run)
        text = (run/'report_ladder.md').read_text()
        assert '严验证 | 1/1 | 100.0% | 1 | 0' in text and '松验证 | 0/1 | 0.0% | 0 | 1' in text
        common.save(run/'toy/C_none.json',dict(source=ladder.digest(senior),diff=''))
        rejects(blind.main,[t],run,private)


if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=common.ROOT) as tmp, patch.object(ladder,'pytest',local_pytest):
        checks(Path(tmp))
        synthetic(Path(tmp))
    print('ALL PASS')
