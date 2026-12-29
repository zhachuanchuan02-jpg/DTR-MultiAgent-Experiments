"""Failure injection against the production scheduler; no CLI clients."""
from fixtures import *
from events import Ledger
from replay import reconstruct
from cost_audit import audit_costs
from audit_stage2 import audit
from plot_stage2 import publish,aligned
import unittest,copy

class FailureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.p,cls.inputs,cls.qs=make()
    def setUp(self):
        temp=tempfile.TemporaryDirectory(dir=BASE/'tests',prefix='fault-')
        self.addCleanup(temp.cleanup)
        self.s=fixture_store(Path(temp.name))
    def engine(self,mode='wave1',only=None):
        io=Sim(self.p,mode)
        e=Engine(self.s,self.p,self.inputs,self.qs,mode,io,FakePool())
        if only is not None:io.triggers[only]=lambda:e.interrupt(15)
        return e
    def test_exclusive_and_symlink(self):
        finder=self.s.root/'.DS_Store'
        finder.write_bytes(b'fixture only')
        finder.chmod(0o644)
        with self.s.lock():
            with self.assertRaises(BlockingIOError):
                with self.s.lock():pass
        self.assertRaises(Block,self.s.write,'../escape','bad')
        (self.s.root/'fake').symlink_to(self.s.root/'state')
        with self.assertRaises(Block):
            with self.s.lock():pass
    def test_intent_without_receipt(self):
        self.s.put('state/intents/unresolved.json',dict(key='unresolved'))
        e=self.engine()
        with self.assertRaisesRegex(Block,'unresolved intent'):e.run()
        self.assertEqual(e.io.count,0)
    def test_wave2_requires_checkpoint(self):
        e=self.engine('wave2')
        self.assertRaises(Amendment,e.run)
        self.assertEqual(e.io.count,0)
        self.assertRaises(Block,publish,self.s,sha(self.p))
    def test_multiple_429_and_drain(self):
        e=self.engine(only=26)
        e.io.faults[3]='429'
        e.io.faults[4]='429'
        with self.assertRaises(Block):e.run()
        self.assertEqual(e.counts['429'],2)
        self.assertEqual(e.io.open,{})
        self.assertLessEqual(e.io.max_active,16)
        ledger=Ledger(self.s,e.plan_sha).replay()
        self.assertEqual(len(ledger.order),e.io.count)
        self.assertLessEqual(min(v['cap'] for v in ledger.requests.values()),12)
        reconstruct(e)
        audit_costs(e)
        for name,keys in ledger.by_name.items():
            if len(keys)==2:
                self.assertEqual(ledger.requests[keys[0]]['identity']['prompt'],ledger.requests[keys[1]]['identity']['prompt'])
    def test_stop_after_failed_delivery(self):
        for reason in ('timeout','thread','invalid','usage','tool'):
            with self.subTest(reason=reason),tempfile.TemporaryDirectory(dir=BASE/'tests') as root:
                s=fixture_store(Path(root))
                e=Engine(s,self.p,self.inputs,self.qs,'wave1',Sim(self.p,'wave1'),FakePool())
                e.io.faults[3]=reason
                with self.assertRaises(Block):e.run()
                self.assertFalse(e.io.open)
                self.assertLessEqual(e.io.count,18)
                restart=Engine(s,self.p,self.inputs,self.qs,'wave1',Sim(self.p,'wave1'),FakePool())
                self.assertRaises(Block,restart.run)
                self.assertEqual(restart.io.sent,[])
    def test_budget_and_baseline_recovery(self):
        e=self.engine(only=7)
        with self.assertRaisesRegex(Block,'signal'):e.run()
        self.assertEqual(e.io.count,7)
        original=e.samples[0]['baseline']
        next0=self.engine()
        next0.io.t=e.now()+2
        next0.io.pct=original['used_percent']+43
        with self.assertRaises(Budget):next0.run()
        self.assertEqual(next0.samples[-1]['baseline'],original)
        self.assertEqual(len(next0.io.sent),1)
        repeat=self.engine()
        self.assertRaises(Budget,repeat.run)
        self.assertFalse(repeat.io.sent)
        expired=self.engine()
        expired.io.t=PREVIOUS_RESET+900
        self.assertRaises(Budget,expired.run)
        self.assertFalse(expired.io.sent)
    def test_short_window_no_smoke(self):
        e=self.engine()
        normal=e.io.sample
        def unavailable(rc):
            return dict(normal(rc),short=[dict(window_minutes=300,used_percent=100,resets_at=e.now()+500)])
        e.io.sample=unavailable
        self.assertRaises(Budget,e.run)
        self.assertEqual(e.io.count,1)
        same=self.engine()
        same.io.t=e.now()+2
        self.assertRaises(Budget,same.run)
        self.assertFalse(same.io.sent)
    def test_malformed_heartbeat(self):
        e=self.engine()
        normal=e.io.sample
        e.io.sample=lambda rc:dict(normal(rc),thread='wrong')
        self.assertRaises(Budget,e.run)
        self.assertEqual(e.io.count,1)
        self.assertFalse(self.s.has('locks/B.json'))
    def test_window_changed_midflight(self):
        e=self.engine()
        normal=e.io.sample
        e.io.sample=lambda rc:dict(normal(rc),resets_at=e.io.reset+(400 if e.io.count>2 else 0))
        self.assertRaises(Budget,e.run)
        self.assertIn('unexpected window',e.samples[-1]['stop'])
        self.assertEqual(e.counts['formal'],32)
    def test_partial_round_and_tamper(self):
        e=self.engine(only=8)
        with self.assertRaisesRegex(Block,'signal'):e.run()
        self.assertEqual(e.counts['formal'],6)
        self.assertFalse(e.io.open)
        replay=self.engine(only=41)
        replay.io.t=e.now()+3
        replay.io.offset=e.io.count
        with self.assertRaisesRegex(Block,'signal'):replay.run()
        self.assertEqual(replay.samples[0]['baseline'],replay.samples[1]['baseline'])
        self.assertFalse(set(e.io.sent)&set(replay.io.sent))
        k=next(k for k in replay.ledger.order if k.startswith('V4M'))
        receipt='calls/'+k+'/receipt.json'
        keep=self.s.get(receipt)
        self.s.put(receipt,dict(keep,events_sha='changed'),replace=True)
        with self.assertRaisesRegex(Block,k):Ledger(self.s,e.plan_sha).replay()
        self.s.put(receipt,keep,replace=True)
        path=self.s.files('rounds/*.json')[0]
        turn=self.s.get(path)
        changed=copy.deepcopy(turn['body']);changed['board'][0]['tip']='tampered'
        self.s.put(path,sealed(changed),replace=True)
        with self.assertRaisesRegex(Block,'board|drift'):reconstruct(replay)
        self.assertRaises(Block,audit,self.s,self.p,self.inputs,self.qs,'partial',FakePool())
        self.assertTrue(self.s.files('audit/runs/*/EXCEPTION.json'))
        self.assertFalse(self.s.has('audit/synthetic_final.json'))
    def test_limit_three_extra(self):
        from quota import Control
        c=Control()
        for j in range(3):c.record(dict(retryable=True,key='q-a'+str(j),ended=iso(),retry_after=0))
        self.assertRaises(Budget,c.record,dict(retryable=True,key='q-a3',ended=iso(),retry_after=0))
    def test_all_fresh_cap(self):
        e=self.engine('all');e.io.pct=6
        self.assertRaises(Budget,e.run)
        self.assertEqual(e.io.count,1)
        self.assertRaises(Amendment,self.engine('wave1').run)
    def test_insufficient_pool_terminates(self):
        e=self.engine()
        e.io.solved=set(self.qs)
        with self.assertRaises(Amendment):e.run()
        self.assertEqual(e.counts['formal'],960)
        self.assertEqual(self.s.get('state/shortfall.json')['N'],0)
        self.assertFalse(self.s.has('locks/B.json') or self.s.has('locks/C.json'))

    def test_unregistered_event_and_negative_flip(self):
        from lean_audit import audit_lean
        e=self.engine(only=17)
        with self.assertRaisesRegex(Block,'signal'):e.run()
        jobs=[]
        reconstruct(e,'partial',jobs)
        self.assertTrue(jobs)
        changed=copy.deepcopy(jobs)
        row=changed[0][-1]
        row['full']={'ok':not row['full']['ok'],'error':'deliberate synthetic flip'}
        report,entries,results=audit_lean(e,changed,FakePool())
        self.assertTrue(report['expanded'] and report['anomalies'] and report['affected'])
        self.assertEqual(report['not_sampled'],0)
        self.s.write('quota/untracked.jsonl','{}\n')
        self.assertRaisesRegex(Block,'unregistered',audit_costs,e)

    def test_lean_interruption_no_repurchase(self):
        class Down(FakePool):
            def submit(self,fn,*args):
                if fn.__name__=='process':
                    f=Future();f.set_exception(TimeoutError('synthetic offline failure'));return f
                return super().submit(fn,*args)
        e=self.engine()
        e.lean=Down()
        with self.assertRaises(TimeoutError):e.run()
        self.assertTrue(e.counts['formal']>0)
        other=self.engine(only=28)
        other.io.t=e.now()+3
        other.io.offset=e.io.count
        with self.assertRaisesRegex(Block,'signal'):other.run()
        self.assertFalse(set(e.io.sent)&set(other.io.sent))
        paid=[k for k in e.io.sent if k.startswith('V4M')]
        self.assertTrue(all(k in other.ledger.checks for k in paid))
        startup=other.ledger.requests[other.io.sent[0]]['started']
        self.assertTrue(all(other.ledger.checks[k]['body']['verified_at']<=startup for k in paid))
        reconstruct(other)
        audit_costs(other)

    def test_resource_timeouts_mandatory_l3(self):
        from lean_audit import audit_lean
        from unittest.mock import patch
        original=FakeWorker.verify
        def timeout(w,q,body,visible=None,side=None):
            if side or body=='exact False.elim':
                return dict(ok=False,error='lean timeout (300s)',seconds=300.01)
            return original(w,q,body,visible,side)
        e=self.engine(only=22)
        with patch.object(FakeWorker,'verify',timeout):
            with self.assertRaisesRegex(Block,'signal'):e.run()
            jobs=[]
            reconstruct(e,'partial',jobs)
            report,entries,results=audit_lean(e,jobs,FakePool())
        self.assertEqual(report['anomalies'],0)
        timed={(job[2]['key'],kind) for job in jobs for kind in ('lemma','full')
               if (job[-1][kind] or {}).get('error')=='lean timeout (300s)'}
        self.assertEqual({kind for _,kind in timed},{'lemma','full'})
        self.assertEqual(timed,{(x['key'],x['kind']) for x in entries
                                if x['classification']=='resource' and not x['ok']})
        self.assertTrue(any(x['error']=='resource' for x in report['strata']))
        self.assertTrue(all(not results[k][kind]['ok'] for k,kind in timed))
        # A fresh success after an earlier timeout must still trigger the flip gate.
        changed,_,_=audit_lean(e,jobs,FakePool())
        self.assertTrue(changed['expanded'] and changed['anomalies'])
