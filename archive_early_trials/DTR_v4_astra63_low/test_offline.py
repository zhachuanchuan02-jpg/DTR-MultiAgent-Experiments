import sys
sys.dont_write_bytecode=True
import unittest, tempfile, uuid
from pathlib import Path
from contextlib import ExitStack, contextmanager
from types import SimpleNamespace
from unittest.mock import patch
import audit_phase1 as review
import run_phase1_probe as engine
import rounds, transport
from core import ROOT, read, write, canonical, now

FIELDS='TIP\nReflexivity.\nNOTE\nDirect.\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\n'

def stream(answer):
    events=[dict(type='thread.started',thread_id=str(uuid.uuid4())),dict(type='turn.started'),
            dict(type='item.completed',item=dict(type='agent_message',text=answer)),
            dict(type='turn.completed',usage=dict(input_tokens=101,cached_input_tokens=10,output_tokens=25,reasoning_output_tokens=5))]
    return ''.join(canonical(event)+'\n' for event in events)

@contextmanager
def isolated(percent):
    with tempfile.TemporaryDirectory(dir=ROOT) as directory,ExitStack() as stack:
        base=Path(directory);data=base/'host'
        def fake(args,prompt,ping):
            assert ping==('--ephemeral' not in args)
            answer='OK' if ping else FIELDS+(':= by rfl' if prompt==engine.SMOKE else 'NONE')
            return SimpleNamespace(stdout=stream(answer).encode(),stderr=b'',returncode=0)
        def sample(receipt):
            return dict(key=receipt['key'],thread=receipt['thread'],timestamp=receipt['ended'],window_minutes=10080,
                        used_percent=percent.get(receipt['key'],10),resets_at=123)
        paths=dict(DATA=data,CALLS=data/'calls',BASE=base/'baseline.json',STOP=base/'stop.json',ROUNDS=data/'rounds',
                   FROZEN=data/'frozen',STAGE=data/'stage.json',PLAN=data/'plan.json',CERT=base/'cert.json',
                   REPORT=base/'report.md',PROGRESS=base/'progress.md',STAGGER=0,session_sample=sample)
        for module in (engine,review,rounds,transport):
            for field,value in paths.items():
                if hasattr(module,field):stack.enter_context(patch.object(module,field,value))
        stack.enter_context(patch.object(transport,'invoke',fake))
        yield

class Offline(unittest.TestCase):
    def test_parser(self):
        for body in ('rfl',':= by\n  rfl','by rfl','```lean\n:= by rfl\n```'):
            parsed=engine.parse(FIELDS+body)
            self.assertTrue(parsed['compliant']);self.assertEqual(parsed['proof'],'rfl')
        parsed=engine.parse(FIELDS+'rfl\nPROOF\nNONE')
        self.assertFalse(parsed['compliant']);self.assertFalse(parsed['proof'])
        self.assertTrue(engine.suspicious('imo_1990_p3'))
        self.assertFalse(engine.balanced([]));self.assertEqual(len(engine.balanced(list(engine.QS)[:7])),7)

    def test_events(self):
        valid=stream('OK')
        self.assertTrue(transport.inspect_events(valid,0)['ok'])
        for extra in ('oops','{"type":"unknown"}','{"type":"item.started","item":{"type":"command_execution"}}'):
            self.assertFalse(transport.inspect_events(valid+extra,0)['ok'])
        self.assertFalse(transport.inspect_events(valid.replace('output_tokens','bad'),0)['ok'])
        slow=transport.inspect_events('{"type":"turn.failed","error":"429"}',1)
        self.assertTrue(slow['retryable'])
        gate=engine.Gate();gate.take('test');gate.release('test',True,0);self.assertEqual(gate.cap,8)
        with isolated({}),patch.object(engine.Gate,'take'),patch.object(engine.Gate,'release'),patch.object(engine,'execute',return_value=slow) as mocked:
            with self.assertRaises(RuntimeError):gate.send('test','',{'question':'test'})
            self.assertEqual(mocked.call_count,4)

    def test_heartbeat(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as directory:
            thread=str(uuid.uuid4());receipt=dict(key='sample',thread=thread,started=now())
            path=Path(directory)/'2026/12/16'/('test-'+thread+'.jsonl')
            weekly=dict(window_minutes=10080,resets_at=123,used_percent=11.1)
            payload=dict(type='token_count',rate_limits=dict(primary=dict(window_minutes=300),secondary=weekly))
            write(path,canonical(dict(timestamp=now(),payload=payload)))
            sample=transport.session_sample(receipt,Path(directory))
            self.assertEqual(sample['used_percent'],11.1)
            self.assertFalse(transport.limit(sample,dict(sample,used_percent=19.09)))
            self.assertTrue(transport.limit(sample,dict(sample,used_percent=19.1)))
            self.assertTrue(transport.limit(dict(sample,used_percent=21),dict(sample,used_percent=22)))
            self.assertTrue(transport.limit(sample,dict(sample,resets_at=124)))

    def test_lean(self):
        with engine.Worker() as worker:
            target=engine.SMALL
            header=worker.static(target);self.assertTrue(header['ok'])
            target=dict(target,type_hash=header['type_hash'])
            self.assertTrue(worker.verify(target,':= by\n  rfl')['ok'])
            lemma=worker.verify(target,'rfl',side=('L11','n + 0 = n'))
            self.assertTrue(lemma['ok']);card=dict(lemma,id='L11')
            self.assertTrue(worker.verify(target,'exact L11',{'L11':card})['ok'])
            for invalid in ('sorry','admit','rfl\n#print axioms DtrGoal','exact L11','exact False.elim','native_decide'):
                self.assertFalse(worker.verify(target,invalid)['ok'])
            drift=worker.verify(dict(target,goal='False'),'rfl')
            self.assertFalse(drift['ok']);self.assertIn('target hash changed',drift['error'])
            with self.assertRaisesRegex(ValueError,'elaborated target drift'):
                worker.verify(dict(target,type_hash='0'),'rfl')
            engine.smoke_ok(transport.inspect_events(stream(FIELDS+':= by rfl'),0),worker)

    def test_synthetic_run(self):
        def verify_smoke(target,body):
            self.assertEqual(target,engine.SMALL);self.assertEqual(body,'rfl')
            return dict(ok=True)
        stub=SimpleNamespace(verify=verify_smoke,close=lambda:None)
        with patch.object(engine,'Worker',return_value=stub),engine.cf.ThreadPoolExecutor(16) as seats,engine.LeanPool() as lean:
            with isolated({'A04':18}):
                with self.assertRaisesRegex(RuntimeError,'increase'):engine.Runner(lean,seats).run()
                self.assertEqual(len(list(engine.CALLS.iterdir())),35)
                review.audit(lean);self.assertFalse(read(review.CERT)['completed'])
            with isolated({'resume0':22}):
                runner=engine.Runner(lean,seats)
                with patch.object(runner,'wave',side_effect=InterruptedError),self.assertRaises(InterruptedError):runner.run()
                runner.lane('V4P01','prefix')
                with self.assertRaisesRegex(RuntimeError,'weekly'):engine.Runner(lean,seats).run()
                review.audit(lean);self.assertEqual(read(review.CERT)['seats'],8)
            with isolated({}):
                runner=engine.Runner(lean,seats);wave=runner.wave
                def interrupt(label,lanes):
                    if label=='A08':raise InterruptedError()
                    wave(label,lanes)
                with patch.object(runner,'wave',interrupt),self.assertRaises(InterruptedError):runner.run()
                engine.Runner(lean,seats).run()
                self.assertEqual(len(list(engine.CALLS.iterdir())),893)
                review.audit(lean);cert=read(review.CERT)
                self.assertTrue(cert['completed']);self.assertEqual(cert['seats'],880)
                path=engine.CALLS/'baseline/events.jsonl';write(path,stream('bad'))
                with self.assertRaisesRegex(ValueError,'receipt seal'):review.audit(lean)

if __name__=='__main__':unittest.main(verbosity=2)
