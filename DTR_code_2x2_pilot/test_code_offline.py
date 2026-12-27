import unittest, itertools, re
from unittest.mock import patch
from common import *
from candidates import git
import run_code_2x2 as run
import eval_hidden as ev
from report_code_2x2 import exact,statistics
from quota import enforce,meter,WINDOW
import transport,isolation

POOL=load('pool24.json')

class Offline(unittest.TestCase):
    def test_provenance(self):
        self.assertTrue(12<=len(POOL)<=24)
        self.assertEqual(len({t['id'] for t in POOL}),len(POOL))
        for t in POOL:
            d=Path('hidden')/t['id'];repo=t['id'].split('-')[0]
            self.assertEqual(git(repo,'rev-parse',t['commit']+'^1').decode().strip(),t['base_commit'])
            self.assertGreaterEqual(len(set(t['files'])),2)
            self.assertTrue(all(p.endswith('.py') and not p.startswith('tests/') for p in t['files']))
            self.assertEqual((d/'gold.patch').read_bytes(),git(repo,'diff',t['base_commit'],t['commit'],'--',*t['files']))
            tp=(d/'test.patch').read_text()
            self.assertTrue(re.search(r'^\+ *(async )?def test_',tp,re.M))
            tests=re.findall(r'^diff --git a/(tests/\S+) ',tp,re.M)
            self.assertEqual(tp.encode(),git(repo,'diff',t['base_commit'],t['commit'],'--',*tests))
            results=load(d/'results.json')
            self.assertEqual([results[k]['rc'] for k in ('old','base','gold','fixed_old')],[0,1,0,0])
            self.assertGreater(t['old_passed'],0)
            self.assertLessEqual(results['old']['s'],5)
            self.assertIn('FAILED tests/',results['base']['out'])
            with zipfile.ZipFile('bases/'+t['id']+'.zip') as z:
                self.assertFalse(any('hidden/' in p or p.endswith('.patch') or '..' in Path(p).parts for p in z.namelist()))
                for p in set(tests+t['files']):
                    if p in z.namelist():self.assertEqual(z.read(p),git(repo,'show',t['base_commit']+':'+p))
                msg=run.prompt(t,'C_fact_off',{},z.namelist())
                for secret in [tp,(d/'gold.patch').read_text(),load(d/'nodes.json')[1],t['commit']]:
                    self.assertNotIn(secret,msg)

    def test_real_regressions(self):
        for repo in {t['repo'] for t in POOL}:
            t=next(x for x in POOL if x['repo']==repo)
            r=check(t)
            self.assertEqual([r[k]['rc'] for k in ('old','base','gold','fixed_old')],[0,1,0,0])
            self.assertLessEqual(r['old']['s'],5)
            self.assertIn('FAILED tests/',r['base']['out'])
            self.assertGreater(passed(r['gold']),0)

    def test_prompts(self):
        tip='可能是宽度计算忽略了颜色'
        s=dict(tip=tip,facts=dict(diff='diff --git a/X',pytest='Traceback FAILED',mre='assert bug()',comment='LEAK'))
        for arm,(f,t) in run.ARMS.items():
            msg=run.prompt(POOL[0],arm,s,[])
            for needle in ('diff --git','Traceback','assert bug()'):self.assertEqual(needle in msg,bool(f))
            self.assertEqual(tip in msg,bool(t))
            self.assertNotIn('LEAK',msg)
        for bad in [tip+'\n+++',tip+'Traceback',tip+' assert',tip+'pytest',tip+'报错']:
            self.assertFalse(run.clean_tip(bad))

    def test_guards(self):
        import common
        self.assertLess(guard(),450000000)
        with patch.object(common,'LIMIT',guard()):
            with self.assertRaises(RuntimeError):guard()
        enforce(0,84.999,21599)
        for v,now in [(85,1),(99,2),(None,0),(1,21600),(float('nan'),0)]:
            with self.assertRaises(RuntimeError):enforce(0,v,now)
        with patch.object(run,'meter',return_value=85),patch.object(run,'turn') as api,tempfile.TemporaryDirectory(dir=ROOT) as tmp,patch.object(run,'RUN',Path(tmp)):
            try:
                with self.assertRaises(RuntimeError):run.ask([],6000,time.monotonic()+180,time.time())
                api.assert_not_called()
            finally:run.STOP.clear()

    def test_seats(self):
        t=POOL[0];path=t['files'][0]
        with zipfile.ZipFile('bases/'+t['id']+'.zip') as z:old=z.read(path).decode()
        ops=[dict(op='edit',path=path,old=old,new=old+'\nX=3\n')]+[dict(op='test')]*9+[dict(op='submit',tip='可能是宽度计算忽略了颜色')]
        def fake(w,args,*a,**kw):
            self.assertNotIn('hidden',os.listdir(w))
            return dict(rc=0,out='132 passed')
        with patch.object(run,'ask',side_effect=[(a,10) for a in ops]),patch.object(run,'pytest',side_effect=fake):
            senior=run.seat(t,'senior',None,time.time())
        self.assertEqual(senior['pytest'],8)
        self.assertIn('X=3',senior['facts']['diff'])
        for arm in run.ARMS:
            with patch.object(run,'ask',return_value=({'op':'submit'},16)) as ask:
                row=run.seat(t,arm,senior,time.time())
                self.assertEqual(row['diff'],'')
                self.assertEqual(ask.call_count,1)

    def test_submit_patch(self):
        t=POOL[0]
        diff=Path('hidden',t['id'],'gold.patch').read_text()
        with patch.object(run,'ask',return_value=({'action':'submit','patch':diff},6000)) as ask:
            row=run.seat(t,'C_fact_off',{},time.time())
            self.assertTrue(row['submitted'] and row['diff'])
            self.assertEqual(row['tokens'],6000)
            ask.assert_called_once()

    def test_freeze(self):
        t=POOL[0]
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp,patch.object(run,'RUN',Path(tmp)),patch.object(ev,'RUN',Path(tmp)):
            with self.assertRaises(FileNotFoundError):ev.main()
            with patch.object(run.sp,'run',return_value=sp.CompletedProcess([],0,stdout='{"diff":"","facts":{}}')) as launch:
                run.batch([t],time.time())
                self.assertEqual(launch.call_count,5)
                run.batch([t],time.time())
                self.assertEqual(launch.call_count,5)
            r=load(Path(tmp)/'frozen.json')['rows'][t['id']]
            for a in run.ARMS:self.assertEqual(r[a]['source'],run.digest(r['senior']))

    def test_blind_score_real_upstream_only(self):
        # No model code is run without the host sandbox.
        t=POOL[0]
        def trusted(w,tests,secure,exclude):
            self.assertTrue(secure)
            return pytest(w,tests,exclude=exclude)
        with patch.object(ev,'pytest',side_effect=trusted):
            bad=ev.evaluate(t,dict(diff=''))
            self.assertTrue(bad['visible'])
            self.assertFalse(bad['regression'])
            good=ev.evaluate(t,dict(diff=Path('hidden',t['id'],'gold.patch').read_text()))
            self.assertTrue(good['visible'] and good['regression'])
        self.assertEqual(run.pool_digest([t]),run.pool_digest([dict(t,runs={})]))

    def test_nodes(self):
        for t in POOL:
            ref=load(Path('hidden',t['id'],'expected.json'))
            self.assertEqual(ref['old'],ref['fixed_old'])
            self.assertEqual(ref['base'].keys(),ref['gold'].keys())
            self.assertIn('failed',ref['base'].values())
            self.assertEqual(list(ref['old'].values()).count('passed'),t['old_passed'])
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            w=Path(tmp)
            def probe(code):
                (w/'test_x.py').write_text('import pytest\n'+code)
                return pytest(w,['test_x.py'])
            original='def test_a(): pass\ndef test_b(): pass\n'
            ref=probe(original)['nodes']
            self.assertTrue(ev.exact_pass(probe(original),ref))
            for fake in ['def test_a(): pass',original.replace('test_a','test_fake'),
                         original+'def test_extra(): pass',
                         '@pytest.mark.skip\n'+original,
                         '@pytest.mark.xfail\n'+original.replace('pass','assert False',1)]:
                self.assertFalse(ev.exact_pass(probe(fake),ref))
            self.assertFalse(ev.exact_pass(dict(rc=0,out='2 passed'),ref))
            with self.assertRaises(ValueError):
                candidate_patch(w,'--- a/test_x.py\n+++ b/test_x.py\n@@ -1 +1 @@\n-import pytest\n+pass\n')

    def test_transport(self):
        events=[dict(type='item.completed',item=dict(type='agent_message',text='{"action":"submit"}')),
                dict(type='turn.completed',usage=dict(output_tokens=17))]
        result=sp.CompletedProcess([],0,stdout='\n'.join(map(json.dumps,events)))
        with patch.dict(os.environ,{},clear=True),patch.object(sp,'run',return_value=result) as launch:
            self.assertEqual(transport.turn([],20,time.monotonic()+5),({'action':'submit'},17))
            args,kw=launch.call_args
            self.assertEqual(args[0][:2],['/opt/homebrew/bin/codex','exec'])
            for flag in ['gpt-6.3-astra','model_reasoning_effort=low','features.shell_tool=false',
                         'features.multi_agent=false','--json','read-only']:
                self.assertIn(flag,args[0])
            self.assertNotIn('--ephemeral',args[0])
            self.assertEqual(json.loads(kw['input'])['remaining_output_tokens'],20)
            self.assertEqual(transport.turn([],16,time.monotonic()+5),({},17))
        with patch.object(run,'ask',return_value=({'action':'submit'},6001)):
            self.assertFalse(run.seat(POOL[0],'C_fact_off',{},time.time())['submitted'])

    def test_session_quota(self):
        from datetime import datetime,timezone
        now=int(time.time())
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            root=Path(tmp);d=root/'2026/12/26';d.mkdir(parents=True)
            def entry(age,n,secondary=1):
                return json.dumps(dict(type='event_msg',timestamp=datetime.fromtimestamp(now-age,timezone.utc).isoformat(),
                    payload=dict(type='token_count',rate_limits=dict(limit_id='codex',
                    primary=dict(used_percent=n),secondary=dict(used_percent=secondary)))))+'\n'
            (d/'b.jsonl').write_text(entry(WINDOW,25))
            with self.assertRaises(RuntimeError):meter(root,now)
            (d/'a.jsonl').write_text(entry(3,84)+entry(1,23,85))
            (d/'b.jsonl').write_text(entry(2,10))
            self.assertEqual(meter(root,now),85)
            with self.assertRaises(RuntimeError):enforce(now-1,meter(root,now),now)

    def test_profile_only(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            profile=isolation.isolate(Path(tmp),[str(PY),'-V'])[2]
            for value in ('(deny default)','(deny network*)','(literal "/dev/null")',
                          str(ROOT/'hidden'),str(Path.home()/'.codex'),str(Path.home()/'.ssh')):
                self.assertIn(value,profile)
        with self.assertRaises(ValueError):isolation.isolate(ROOT/'hidden',[str(PY)])

    def test_factor_isolation(self):
        senior=dict(tip='可能是宽度计算忽略了颜色',facts=dict(diff='FACT_SECRET',mre_output='MRE_SECRET'),diff='RAW_SECRET')
        expected={'C_fact_off':set(),'C_fact_only':{'FACT'},'C_tip_only':{'TIP'},'C_both':{'FACT','TIP'}}
        for arm,keys in expected.items():
            self.assertEqual(set(run.handoff(arm,senior)),keys)
            with patch.object(run,'ask',return_value=({'action':'submit'},20)) as ask:
                run.seat(POOL[0],arm,senior,time.time())
                transcript=str(ask.call_args.args[0])
                self.assertNotIn('RAW_SECRET',transcript)
                self.assertEqual('MRE_SECRET' in transcript,'FACT' in keys)
                self.assertEqual(senior['tip'] in transcript,'TIP' in keys)
        with self.assertRaises(RuntimeError):guard(450_000_000-guard())

    def test_statistics(self):
        v=[0,1,2,-1,2]
        direct=sum(abs(sum(x*y for x,y in zip(v,sign)))>=abs(sum(v)) for sign in itertools.product([-1,1],repeat=len(v)))/2**len(v)
        self.assertEqual(exact(v),direct)
        self.assertEqual(exact([1]*24),2**-23)
        def score(x):return dict(visible=True,regression=bool(x),patch=True,asset=True)
        r={k:score(x) for k,x in zip([*run.ARMS,'senior'],[1,0,0,1,0])}
        self.assertIn('假阳性污染率 1/1',statistics([r])[-1])
        self.assertIn('反向翻盘率 0/1',statistics([r])[-1])

if __name__=='__main__':unittest.main(verbosity=2)
