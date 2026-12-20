"""Never invoke a model. All generated fixtures live in disposable subdirectories here."""
import sys
sys.dont_write_bytecode=True
import unittest,tempfile,types,uuid
from unittest.mock import patch
from contextlib import ExitStack
import core,transport as s,run_hard_probe as r,audit_and_report as audit
from protocol import *

CONTENT='TIP\ntry simp\nNOTE\ncheck\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\n:= by\n  exact True.intro'
def stream(text,tid=None):
    return ''.join(canonical(z)+'\n' for z in [
        dict(type='thread.started',thread_id=tid or str(uuid.uuid4())),
        dict(type='turn.started'),
        dict(type='item.completed',item=dict(type='agent_message',text=text)),
        dict(type='turn.completed',usage=dict(input_tokens=100,cached_input_tokens=30,output_tokens=20,reasoning_output_tokens=5))])
class Tests(unittest.TestCase):
    def test_parse(self):
        self.assertTrue(parse(CONTENT)['compliant'])
        for x in ['by ','by\n  ',':= by ',':=by\n  ',':=\nby\n  ','']:
            self.assertEqual(parse('PROOF\n'+x+'exact h')['proof'],'exact h')
        self.assertEqual(parse('JUSTIFY\n:= by\n  rfl')['justify'],'rfl')
        self.assertEqual(parse('PROOF\nby_cases h : True')['proof'],'by_cases h : True')
        self.assertEqual(parse('PROOF\nhave a := by rfl')['proof'],'have a := by rfl')
        self.assertEqual(parse('PROOF\n:= by := by rfl')['proof'],':= by rfl')
        self.assertEqual(parse(CONTENT+'\nPROOF\n')['proof'],'')
        self.assertFalse(parse(CONTENT+'\nPROOF\nrfl')['compliant'])
    def test_jsonl(self):
        raw=stream(CONTENT)
        good=s.inspect_events(raw,0)
        self.assertTrue(good['ok']);self.assertEqual(good['usage']['total_tokens'],120)
        self.assertEqual(good['usage']['uncached_input_tokens'],70)
        self.assertIsNone(good['truncated'])
        self.assertTrue(s.inspect_events(raw.replace('"usage":','"finish_reason":"length","usage":'),0)['truncated'])
        for t in ['mcp_tool_call','command_execution','file_change','web_search','strange_tool']:
            extra=''.join(canonical(dict(type='item.'+k,item=dict(id='a',type=t)))+'\n' for k in ['started','completed'])
            b=s.inspect_events(extra+raw,0)
            self.assertFalse(b['ok']);self.assertEqual(b['tool_count'],1)
        self.assertFalse(s.inspect_events(raw,1)['ok'])
        self.assertFalse(s.inspect_events(raw.replace('reasoning_output_tokens','missing'),0)['ok'])
        self.assertFalse(s.inspect_events(raw+'invalid',0)['ok'])
        self.assertTrue(s.inspect_events('',1,False,'HTTP 429')['retryable'])
        self.assertTrue(s.inspect_events('',124,True)['retryable'])
        self.assertFalse(s.inspect_events(raw,124,True)['retryable'])
    def test_quota(self):
        b=lambda x,w=1:dict(resets_at=w,used_percent=x)
        self.assertIsNone(s.limit(b(5),b(10.9)))
        self.assertTrue(s.limit(b(5),b(11)))
        self.assertTrue(s.limit(b(10),b(14)))
        self.assertTrue(s.limit(b(3),b(3,2)))
        with tempfile.TemporaryDirectory(dir=ROOT) as path:
            d=Path(path)/'2026/12/15';d.mkdir(parents=True)
            tid=str(uuid.uuid4());rc=dict(thread=tid,started=now(),key='test')
            f=d/('rollout-'+tid+'.jsonl')
            def line(w,t):
                return canonical(dict(timestamp=t,payload=dict(type='token_count',rate_limits=dict(
                    limit_id='codex',primary=dict(used_percent=7,window_minutes=w,resets_at=123)))))+'\n'
            f.write_text(line(10080,'2000-01-01T00:00:00Z')+line(300,now()))
            self.assertIsNone(s.session_sample(rc,Path(path)))
            f.write_text(line(10080,now()).replace('primary','secondary'))
            self.assertEqual(s.session_sample(rc,Path(path))['used_percent'],7)
            f.write_text(line(10080,now()))
            self.assertEqual(s.session_sample(rc,Path(path))['used_percent'],7)
    def test_private(self):
        me=blank();me['own']['L11']=dict(goal='x = 12',share=False)
        e=dict(tip='Try x=12',lemma_goal='',shared=False)
        self.assertEqual(public_tip(e,me)[0],'')
        board=[new_card(i,'hint'+str(i),None,None) for i in SEATS]
        for a in ARMS:
            text,meta,_,_=r.prompt_for('H01',a,4,1,[blank() for i in SEATS],[],board)
            self.assertEqual(meta['new_peers'],[2,3,4] if a.startswith('on') else [])
            self.assertEqual('hint2' in text,a.startswith('on'))
    def test_retry(self):
        runner=r.Runner()
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp, patch.object(r,'SLOW',Path(tmp)/'slow'),patch.object(r,'CALLS',Path(tmp)/'calls'),patch.object(r,'execute',return_value=dict(ok=False,throttle=True,retryable=True,usage={},exit_code=1,text='',tool_count=0,elapsed_ns=1,truncated=None)) as send,patch.object(runner.halt,'wait',return_value=False):
            with self.assertRaises(RuntimeError):runner.seat('H01','prefix',1,1,('',{}))
            self.assertEqual(send.call_count,4);self.assertTrue(runner.slow.is_set())
    def test_all_solved(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp,patch.object(r,'PLAN',Path(tmp)/'plan'),patch.object(r,'END',Path(tmp)/'end'),patch.object(r,'select',return_value={'unsolved':[], 'selected':[]}):
            with patch.object(r.Runner,'stage') as stage:
                r.experiment(r.Runner())
                stage.assert_called_once_with(list(QS))
    def test_flow(self):
        # Protocol state, I/O and replay use real code. No real model or theorem claim.
        with tempfile.TemporaryDirectory(dir=ROOT) as path,ExitStack() as stack:
            tmp=Path(path)
            for mod in [core,s,r,audit]:
                for k,v in list(vars(mod).items()):
                    if isinstance(v,Path) and ROOT in v.parents:
                        stack.enter_context(patch.object(mod,k,tmp/v.relative_to(ROOT)))
            import blind
            blind.names()
            s.WORK.mkdir();s.AUDIT.mkdir()
            stack.enter_context(patch.object(r,'seal_config',return_value={'offline':1}))
            stack.enter_context(patch.object(audit,'seal_config',return_value={'offline':1}))
            def fake(args,prompt,ping):
                content='OK' if prompt==s.PING else CONTENT
                return types.SimpleNamespace(returncode=0,stdout=stream(content).encode(),stderr=b'')
            stub=stack.enter_context(patch.object(s,'invoke',side_effect=fake))
            stack.enter_context(patch.object(s,'session_sample',side_effect=lambda b:dict(
                key=b['key'],thread=b['thread'],timestamp=now(),used_percent=6,window_minutes=10080,resets_at=99999)))
            s.heartbeat('baseline');s.heartbeat('baseline')
            self.assertEqual(stub.call_count,1)
            put(r.DATA/'config.json',r.seal_config());put(r.STAGE,dict(start=time.time()))
            class MockWorker:
                def verify(self,*args,**kwargs):return dict(ok=False,error='fixture')
            runner=r.Runner()
            for i in range(2):runner.pool.put(MockWorker())
            runner.stage(list(QS)[:4])
            self.assertEqual(stub.call_count,34)
            events,jobs,receipts,samples=audit.reconstruct()
            self.assertEqual(len(events),32)
            runner.stage(list(QS))
            self.assertEqual(stub.call_count,1+192+6)
            runner.stage(list(QS))
            self.assertEqual(stub.call_count,1+192+6)
            plan=r.select();put(r.PLAN,plan)
            self.assertEqual(len(plan['unsolved']),24)
            self.assertEqual(Counter(QS[p]['domain'] for p in plan['selected']),dict.fromkeys(DOM,2))
            runner.stage(plan['selected'],plan)
            put(r.END,dict(end=time.time(),unsolved=list(QS)))
            events,jobs,receipts,samples=audit.reconstruct()
            self.assertEqual((len(events),len(jobs),len(receipts)),(768,0,777))
            audit.report(events,receipts,samples,dict(claims=0,full=0,passed=0,mentions=0))
            self.assertTrue(all(b['event_mentions']==0 for b in receipts.values()))
            self.assertIn('六档全败',audit.REPORT.read_text())
            self.assertIn('已完成',audit.REPORT.read_text())
            p=r.rd(plan['selected'][0],'off2',4);x=read(p);x['events'][0]['new_peers']=[2]
            put(p,x)
            with self.assertRaises(ValueError):audit.reconstruct()
            with self.assertRaises(RuntimeError):s.guard(dict(used_percent=6,resets_at=1),dict(used_percent=14,resets_at=1))
            self.assertTrue(s.STOP.exists())
            with self.assertRaises(ValueError):s.execute('never','',dict(kind='seat'))
            self.assertEqual(stub.call_count,777)
    def test_costs(self):
        rows=[dict(arm='prefix',round=j//4+1,usage=dict(output_tokens=401+j,reasoning_output_tokens=120-j,total_tokens=1300+j),verified=j>=4,attempt=str(j)) for j in range(8)]
        x=audit.summary(rows)
        self.assertEqual(x['minima'],dict(output_tokens=405,reasoning_output_tokens=113,total_tokens=1304))
        self.assertEqual(x['first_cost']['output_tokens'],3236)
        self.assertIn('| output_tokens | 400 | 0/1（0.00%） | H01 |',audit.budgets({'H01':x}))
        self.assertIn('| output_tokens | 600 | 1/1',audit.budgets({'H01':x}))
    def test_blind(self):
        self.assertTrue(s.suspicious('IMO 2010 P1'))
        self.assertTrue(s.suspicious(next(iter(__import__('blind').names()))))
        self.assertEqual(blind('AIME 1991'),'[withheld]')
        self.assertFalse(s.suspicious('try simp'))
        from inspect_pool import avail
        from blind import has_excerpt
        for l in (AUDIT/'provenance_private.jsonl').read_text().splitlines():
            row=json.loads(l)
            if 'index' in row:self.assertTrue(has_excerpt(avail[row['index']]['solution']))
    def test_masks(self):
        for n in range(25):
            pick=balanced(list(QS)[:n])
            self.assertEqual(len(pick),min(n,8))
            if n<=8:self.assertEqual(set(pick),set(list(QS)[:n]))
        with self.assertRaises(ValueError):balanced(['H01','H01'])
    def test_stop(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as path,patch.object(s,'STOP',Path(path)/'stop'):
            with self.assertRaises(RuntimeError):s.guard(dict(used_percent=4.1,resets_at=1),dict(used_percent=10.1,resets_at=1))
            self.assertTrue(s.STOP.exists())
            self.assertTrue(s.limit(dict(used_percent=14,resets_at=1),dict(used_percent=14,resets_at=1)))
if __name__=='__main__':unittest.main(verbosity=2)
