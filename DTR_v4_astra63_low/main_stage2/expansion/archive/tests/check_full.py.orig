"""End-to-end acceptance in isolated stores. Never accepts real responses."""
import tempfile,unittest,copy,gc
from fixtures import *
from audit_stage2 import audit,validate_certificate,validate_wave1
from plot_stage2 import publish,aligned,verify_archive
from stats_format import compare
from run_stage2 import dry
from prepare import verify_old,code_hashes,freeze,load_plan
from verifier import lean_version
from protocol import configure

def fixed_state():
    s=Store()
    names=('calls','quota','rounds','locks','config','state','frozen','results','audit','figures','empty_cwd')
    return {x:sha(s.raw(x)) for d in names for x in s.files(d+'/**/*')}

def signature(engine):
    rows={}
    for k,c in engine.ledger.checks.items():
        if not k.startswith('V4M'):continue
        e=c['body']['item'][0]
        rows[k.rsplit('-a',1)[0]]=[e['reply_sha'],e['action'],e['verified'],e['shared'],e['new_peers'],e['visible'],e['usage'],e['private_sha'],e['card_sha']]
    return sha(rows)

def retain_synthetic(s,cert,summary):
    # Only retain the explicitly watermarked derived products, not the large test journal.
    stamp=sha(code_hashes())[:16]
    target=BASE/'tests'/'synthetic'/stamp
    Store().directory(target.relative_to(BASE))
    dest=Store(target,synthetic=True)
    if not dest.has('SHA256SUMS'):
        for name in [*s.files('figures/**/*'),'results/aligned.json','STAGE2_REPORT.md','audit/synthetic_final.json']:
            dest.write(name,s.raw(name))
        dest.put('synthetic_validation.json',summary)
        names=[*dest.files('figures/**/*'),'results/aligned.json','STAGE2_REPORT.md','audit/synthetic_final.json','synthetic_validation.json']
        dest.write('SHA256SUMS',''.join(sha(dest.raw(n))+'  '+n+'\n' for n in sorted(names)))
    verify_archive(dest)
    require(dest.get('synthetic_validation.json')==summary,'fixture rerun changed')
    print('SYNTHETIC evidence',str(target.relative_to(BASE)),flush=True)

class FullProcess(unittest.TestCase):
    def test_offline_freeze_and_dry(self):
        origin=fixed_state()
        with tempfile.TemporaryDirectory(dir=BASE/'tests',prefix='plan-') as tmp:
            s=fixture_store(Path(tmp))
            p=freeze(s)
            a=s.raw('locks/A.json')
            self.assertEqual(p,freeze(s))
            self.assertEqual(s.raw('locks/A.json'),a)
            p,inputs=load_plan(s)
            snapshot={name:sha(s.raw(name)) for name in s.files('**/*')}
            for mode in ('wave1','wave2','all'):dry(p,inputs,mode)
            self.assertEqual({name:sha(s.raw(name)) for name in s.files('**/*')},snapshot)
            other=copy.deepcopy(p)
            other['statistics']['alpha']='0.10'
            s.put('locks/A.json',sealed(other),replace=True)
            self.assertRaises(Amendment,freeze,s)
            self.assertRaises(Block,load_plan,s)
        self.assertEqual(origin,fixed_state())

    def test_two_waves_vs_interrupted_all(self):
        before=fixed_state()
        old=verify_old()
        p,inputs,qs=make()
        def engine(s,mode,**opts):
            return Engine(s,p,inputs,qs,mode,Sim(p,mode,**opts),FakePool())
        with tempfile.TemporaryDirectory(dir=BASE/'tests',prefix='split-') as temp:
            s=fixture_store(Path(temp))
            wave1=engine(s,'wave1')
            wave1.io.faults.update({j:'reconnect' for j in (1,3,4,5,6)})
            wave1.run()
            self.assertEqual(wave1.counts['429'],5)
            self.assertFalse(any(not k.endswith('-a0') for k in wave1.io.sent))
            self.assertEqual((wave1.committed,len(wave1.snaps),wave1.counts['repeat']),(5144,103,0))
            self.assertEqual(wave1.io.max_active,16)
            self.assertEqual(len(wave1.c['body']['remaining']),5760)
            self.assertEqual(len(wave1.c['body']['first36']),4320)
            self.assertEqual(len(wave1.b['body']['enrolled']),72)
            self.assertEqual(len([x for x in wave1.b['body']['enrolled'] if x['repeat']]),12)
            for k in range(1,5):
                self.assertEqual(sum(wave1.b['body']['role_clearances']['repeat'+str(k)]),12*k)
            c=wave1.c
            # Simulate a crash immediately after the terminal sample but prior to C.
            for name in ('locks/C.json','state/wave1.complete.json'):
                self.assertTrue(s.synthetic and BASE/'tests' in s.root.parents)
                s.path(name).unlink()
            recovered=engine(s,'wave1')
            recovered.run()
            self.assertEqual(recovered.c,c)
            self.assertEqual(recovered.io.sent,[])
            del recovered
            del wave1
            gc.collect()
            first=audit(s,p,inputs,qs,'wave1',FakePool())
            self.assertEqual(len(s.get(first['layers']['L2']['file'])['backoff']),5)
            self.assertTrue(first['partial'] and not first['completed'])
            validate_wave1(s,sha(p),c)
            self.assertRaises(Block,aligned,s,sha(p))
            early=engine(s,'wave2')
            early.c=c
            early.io.t=PREVIOUS_RESET-1
            self.assertRaises(Budget,early.prepare_mode)
            self.assertEqual(early.io.sent,[])
            wave2=engine(s,'wave2')
            wave2.run()
            self.assertEqual(len([k for k in wave2.io.sent if k.startswith('V4M')]),5760)
            self.assertFalse(any('-prefix-' in k for k in wave2.io.sent))
            self.assertEqual((wave2.committed,wave2.counts['prefix'],wave2.counts['primary'],wave2.counts['repeat']),(10904,824,8640,1440))
            self.assertEqual(len(wave2.ledger.used),len(wave2.ledger.order))
            self.assertEqual(wave2.io.max_active,16)
            goal=signature(wave2)
            keys=[v['identity']['logical'] for v in wave2.ledger.requests.values() if v['identity']['meta']['kind']=='seat']
            self.assertEqual(len(keys),len(set(keys)))
            for a in ARMS:
                self.assertEqual(wave2.counts['repeat/'+a],144)
                self.assertEqual(wave2.counts['primary/'+a],864)
            print('split',len(keys),'unique seats, 2 windows; full four-layer synthetic audit',flush=True)
            del wave2
            gc.collect()
            cert=audit(s,p,inputs,qs,'final',FakePool())
            self.assertTrue(cert['synthetic'] and cert['completed'])
            self.assertEqual(cert['unknown_extra'],0)
            validate_certificate(s,'final',sha(p))
            L4=s.get(cert['layers']['L4']['file'])
            self.assertEqual(L4['difference_rows'],0)
            self.assertEqual(L4['B'],20000)
            self.assertEqual(L4['bootstrap_A'],L4['bootstrap_B'])
            self.assertEqual((L4['n'],L4['repeats']),(72,12))
            from unittest.mock import patch
            original=s.write
            def partial_plot(name,*args,**kwargs):
                if name=='figures/02_fixed.png':raise OSError('synthetic publication interruption')
                return original(name,*args,**kwargs)
            with patch.object(s,'write',side_effect=partial_plot):
                self.assertRaises(OSError,publish,s,sha(p))
            self.assertFalse(s.has('SHA256SUMS'))
            publish(s,sha(p));publish(s,sha(p))
            self.assertTrue('SYNTHETIC' in s.raw('STAGE2_REPORT.md').decode())
            self.assertEqual(len(s.files('figures/*.pdf')),15)
            for x in s.files('figures/*.pdf'):
                self.assertTrue(s.raw(x).startswith(b'%PDF-'))
                self.assertTrue(s.raw(x[:-4]+'.png').startswith(b'\x89PNG'))
                self.assertIn(b'SYNTHETIC',s.raw(x[:-4]+'.svg'))
            cert,t=aligned(s,sha(p))
            for k,v in t['truncation'].items():self.assertEqual(v[-1]['wins'],t['arms'][k.split('/')[0]]['wins'])
            self.assertTrue(all(row['violations']==0 for row in t['knowledge'].values()))
            self.assertTrue(all(x['round']['seats']<=x['full']['seats'] for x in t['savings'].values()))
            short=copy.deepcopy(t);short['arms']['on2']['wins']+=1
            self.assertEqual(compare(t,short)[0]['path'],'/arms/on2/wins')
            path=cert['path']+'/B_tables.json'
            s.put(path,short,replace=True)
            self.assertRaises(Block,aligned,s,sha(p))
            s.put(path,t,replace=True)
            unchanged=engine(s,'wave2')
            unchanged.run()
            self.assertFalse(unchanged.io.sent)
            summary=dict(synthetic=True,real_model_calls=0,wave1=5144,wave2=5760,S=103,main=72,repeat=12,formal=10904,
                peak=16,bootstrap=20000,indices_sha=L4['bootstrap_A'],differences=0,signature=goal,
                attempts=cert['attempts'],rechecks=cert['rechecks'],tables=cert['table_sha'],figures=15)
            retain_synthetic(s,cert,summary)
            del unchanged
            gc.collect()
        with tempfile.TemporaryDirectory(dir=BASE/'tests',prefix='continuous-') as temp:
            s=fixture_store(Path(temp))
            interrupted=engine(s,'all',reverse=True)
            interrupted.io.triggers[1071]=lambda:interrupted.interrupt(2)
            with self.assertRaisesRegex(Block,'signal'):interrupted.run()
            self.assertFalse(interrupted.io.open)
            self.assertIsNotNone(interrupted.b)
            prior=interrupted.samples[0]['baseline']
            resume=engine(s,'all',reverse=True)
            resume.io.t=interrupted.now()+15
            resume.io.offset=interrupted.io.count
            resume.run()
            self.assertFalse(set(interrupted.io.sent)&set(resume.io.sent))
            self.assertEqual(resume.committed,10904)
            self.assertEqual(resume.counts['prefix'],824)
            self.assertTrue(all(x['baseline']==prior for x in resume.samples))
            self.assertEqual(len(resume.c['body']['remaining']),5760)
            self.assertEqual(signature(resume),goal)
            self.assertGreater(len(s.files('quota/stops/*.json')),0)
            print('all · interrupted half-round + resume, identical per-seat semantic signature',goal,flush=True)
        self.assertEqual(old,verify_old())
        self.assertEqual(before,fixed_state())
