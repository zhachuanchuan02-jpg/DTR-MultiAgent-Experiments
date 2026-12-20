"""Blinded expansion checks and a fully independent synthetic journal across the stop."""
from fixtures import *
import copy,gc,unittest
from audit_stage2 import audit
from prepare import code_hashes
from independent_design import independent_enrollment
from protocol import suspicious,configure
from expansion.build import build,compare_to,compare_v3
from run_stage2 import parse_args
from expand_stage2 import require_clearance

LOSSES={'alg':8,'num':12,'fun':13,'dis':16}
def fixture():
    root,inputs,qs=make()
    rows=expansion_rows()
    src={r['id']:r['source'] for r in map(strict_load,(XP/'provenance_private.jsonl').read_bytes().splitlines())}
    p=dict(root,index=append_queue(root['index'],rows,src),origin_plan=sha(root),expansion={'prior_segments':1})
    return root,p,inputs,synthetic_inputs(p)

class Expansion(unittest.TestCase):
    def test_material_and_shield(self):
        result,meta=build()
        self.assertEqual((result['static'],result['tactic_failures']),(80,800))
        self.assertLess(max(result['max_internal'],result['max_previous']),.85)
        old=prepare_inputs();qs=pool_rows()
        root=dict(index=schedule(qs,old['sources']),slots=allocation())
        p,i=expanded_plan(root,old,3)
        self.assertEqual(p['index'][:120],root['index'])
        self.assertEqual(p['slots'],root['slots'])
        self.assertEqual(len(pool_rows(p)),200)
        configure(i['shield'])
        for x in meta:
            self.assertTrue(suspicious(x['name']))
            if x.get('alias'):self.assertTrue(suspicious(x['alias']))
            if x.get('solution_sha'):self.assertIn(x['solution_sha'],i['shield']['whole_proof_sha'])
        self.assertRaises(Block,compare_to,meta[:1],meta[:1])
        other=dict(meta[0],name='new_reference',alias='',raw_sha='',decl_sha='f'*64,type_hash='1',solution_sha='',refined_sha='')
        self.assertRaisesRegex(Block,'near collision',compare_to,[other],meta[:1])
        self.assertEqual([x['rank'] for x in p['index']],list(range(1,201)))
        for d,n in EXP_COUNTS.items():
            self.assertEqual([x['domain_rank'] for x in p['index'] if x['domain']==d],list(range(1,n+31)))
    def test_complete_legacy_exclusions(self):
        rows=[strict_load(line) for line in (XP/'provenance_private.jsonl').read_bytes().splitlines()]
        result=compare_v3(rows)
        self.assertEqual(result['count'],440)
        self.assertEqual(set(result['scores']),{f'V4X{j:03d}' for j in range(1,81)})
        self.assertLess(result['max_similarity'],.85)
        self.assertEqual([result[k] for k in ('name_hits','decl_hits','type_hits')],[0,0,0])
        for n,d in ((27,'dis'),(68,'alg')):
            self.assertEqual(rows[n-1]['domain'],d)
        self.assertEqual(Counter(r['source'] for r in rows if r['domain']=='dis'),
                         {'PutnamBench':6,'FormalMATH':6})
        self.assertGreaterEqual(sum(r['domain']=='alg' and r['source']=='PutnamBench' for r in rows),24)

    def test_limits_and_closed_gate(self):
        self.assertEqual(LIMITS,dict(wave1=[43,68],wave2=[50,65],all=[70,80]))
        args='--live --mode wave1 --resume --max-inflight 16 --lean-workers 4 --max-delta-pp 43 --max-used-pct 68'.split()
        self.assertEqual(parse_args(args).max_used_pct,68)
        for delta in ('42','44'):
            args[-3]=delta
            self.assertRaises(Block,parse_args,args)
        args[-3]='35';args[-1]='60'
        self.assertRaises(Block,parse_args,args)
        with tempfile.TemporaryDirectory(dir=BASE/'tests') as tmp:
            self.assertRaises(Amendment,require_clearance,fixture_store(Path(tmp)))
    def test_new_budget_keeps_baseline_margin_and_hard_stop(self):
        from quota import assess,headroom
        old=PREVIOUS_RESET
        base=dict(used_percent=21,utc=iso(old-500000),resets_at=old,short=[])
        history=[dict(mode='wave1',sample=base),
                 dict(mode='wave1',sample=dict(base,utc=iso(old-360000),used_percent=33))]
        for pct,expected in [(33,''),(33.81818,''),(33.81819,'forecast plus 2 pp unavailable'),
                             (34,'forecast plus 2 pp unavailable'),(63,'1 pp safety reserve'),
                             (64,'net weekly limit'),(68,'absolute weekly limit')]:
            x=dict(base,used_percent=pct,utc=iso(old-300000))
            first,why=assess('wave1',x,history,4960,True,None)
            self.assertEqual(first,base)
            self.assertEqual(why,expected)
        self.assertEqual(headroom('wave1',base,history[1]['sample']),31)
        self.assertEqual(assess('wave1',dict(base,used_percent=32,utc=iso(old-300000)),history,4960,True,None)[1],
                         'same-window decrease')

    def test_historical_forecast_not_reinterpreted(self):
        from cost_audit import balance
        p=dict(expansion={'prior_segments':3},wave1_budget_from_segment=5)
        x=dict(key='fixture',used_percent=21,resets_at=PREVIOUS_RESET,utc=iso(PREVIOUS_RESET-410000),short=[])
        samples=[]
        for segment,percent,stop,remaining,left in [(1,21,'',5144,35),(2,22,'',4800,34),(3,27,'',4320,29),
            (4,33,'forecast plus 2 pp unavailable',4960,30),(5,33,'',4960,31)]:
            record=dict(mode='wave1',segment=segment,reason='startup',stop=stop,remaining=remaining,
                        baseline=x,sample=dict(x,utc=iso(PREVIOUS_RESET-410000+(segment-1)*1000),used_percent=percent))
            samples.append(record)
            self.assertEqual(balance(samples,segment-1,record,None,p,None),left)
        with self.assertRaises(Block):balance(samples,3,dict(samples[3],stop=''),None,p,None)
        with self.assertRaises(Block):balance(samples,4,dict(samples[4],stop=samples[3]['stop']),None,p,None)

    def test_window_change_requires_explicit_authorization(self):
        from quota import validate_authorization
        with tempfile.TemporaryDirectory(dir=BASE/'tests') as tmp:
            s=fixture_store(Path(tmp));t=PREVIOUS_RESET
            self.assertRaises(Budget,validate_authorization,s,'wave1',t,t+1,'demo')
            path='quota/approved-wave1-'+str(t)+'.json'
            consent=dict(plan_sha='demo',expired=t,action='continue unfinished wave1 only',delta=42,cap=68,approved_by_user=True)
            s.put(path,consent)
            self.assertRaises(Amendment,validate_authorization,s,'wave1',t,t+1,'demo')
            s.put(path,dict(consent,delta=43),replace=True)
            self.assertTrue(validate_authorization(s,'wave1',t,t+1,'demo'))
            self.assertFalse(validate_authorization(s,'wave2',t,t+1,'demo'))

    def test_deficits_and_exhaustion(self):
        root,p,_,_=fixture()
        for scenario in ('balanced','fallback','none'):
            done={};batches=[]
            while True:
                group,assignment,gaps=accrue(p['index'],p['slots'],done)
                if not group:break
                batches.append(group)
                for q in group:
                    r=next(x for x in p['index'] if x['id']==q)
                    done[q]=(r['domain_rank']>LOSSES[r['domain']] if q.startswith('V4M') else
                             scenario=='none' or (scenario=='fallback' and r['domain']=='dis'))
            if scenario=='none':
                self.assertEqual((len(done),len(gaps)),(200,23))
                self.assertEqual(gap_table(p,{q:sealed(dict(solved=v)) for q,v in done.items()})['N'],49)
                continue
            self.assertEqual(independent_enrollment(p,done),(batches,assignment))
            self.assertEqual((len(assignment),len(set(assignment.values())),len(gaps)),(72,72,0))
            if scenario=='balanced':
                self.assertEqual(len(done),143)
                self.assertEqual([len(b) for b in batches[30:]],[4,4,3,3,3,2,1,1,1,1])
            else:
                self.assertEqual(sum(q.startswith('V4X') and any(x['domain']=='dis' and x['id']==q for x in p['index']) for q in done),12)
                self.assertTrue(all(len(b)==1 for b in batches[-2:]))
    def test_wave2_window_isolation(self):
        from quota import assess
        old=PREVIOUS_RESET
        cmd='--live --mode wave2 --resume --max-inflight 16 --lean-workers 4 --max-delta-pp {} --max-used-pct {} {}'
        for d,c,flag in [(98,98,'--old-window-prerun'),(50,65,'--require-new-window')]:
            parse_args(cmd.format(d,c,flag).split())
        for d,c,flag in [(90,90,'--old-window-prerun'),(98,98,''),(98,98,'--require-new-window'),(50,65,'--old-window-prerun'),
                         (38,65,'--require-new-window'),(98,98,'--old-window-prerun --require-new-window')]:
            self.assertRaises(Block,parse_args,cmd.format(d,c,flag).split())
        x=dict(utc=iso(old-5000),resets_at=old,used_percent=72,short=[])
        y=dict(x,utc=iso(old+100),resets_at=old+604800,used_percent=20)
        def gate(z,early,prev=None,start=True):
            h=[] if prev is None else [dict(mode='wave2',sample=prev)]
            return assess('wave2',z,h,5760,start,old,prerun=early)[1]
        self.assertFalse(gate(x,True))
        self.assertTrue(gate(x,False));self.assertTrue(gate(y,True))
        self.assertTrue(gate(dict(x,resets_at=old+10),True))
        self.assertTrue(gate(y,False,x,False));self.assertFalse(gate(y,False,x))
        self.assertEqual(gate(dict(y,used_percent=32),False,x),'forecast plus 2 pp unavailable')
        self.assertTrue(gate(dict(y,utc=iso(old+200),resets_at=old+604900),False,y))
        for pct,why in [(96,''),(97,'1 pp safety reserve'),(98,'absolute weekly limit'),(99,'absolute weekly limit')]:
            self.assertEqual(gate(dict(x,used_percent=pct),True),why)

    def test_wave2_boundary_pins(self):
        from prepare import SPLIT_BEFORE,SPLIT_BEFORE_SHA,SPLIT_PARENT,BUDGET_LOCK,SPLIT_FILES
        s=Store()
        self.assertEqual(sha(s.raw(SPLIT_BEFORE)),SPLIT_BEFORE_SHA)
        b=check_sha(s.get(SPLIT_BEFORE),'boundary')
        self.assertEqual(sha(s.raw(BUDGET_LOCK)),SPLIT_PARENT)
        for f,h in b['files'].items():self.assertEqual(sha(s.raw(f)),h)
        from prepare import SPLIT_LOCK,RUNTIME_LOCK,RUNTIME_FILES,META_FILES,metadata_evidence
        prior=b['code']
        for path,allowed in ((SPLIT_LOCK,SPLIT_FILES),(RUNTIME_LOCK,RUNTIME_FILES)):
            patch=check_sha(s.get(path),path)
            self.assertEqual(patch['prior_code'],sha(prior))
            self.assertEqual(set(patch['changes']),allowed)
            self.assertTrue(all(prior[k]!=v for k,v in patch['changes'].items()))
            prior={**prior,**patch['changes']}
            self.assertEqual(sha(prior),patch['code_sha'])
        self.assertEqual(prior,metadata_evidence(s)['code'])
        from prepare import META_LOCK,OLD98_FILES
        delta=s.get(META_LOCK)['body']['changes']
        self.assertEqual(set(delta),META_FILES)
        prior={**prior,**delta}
        from prepare import OLD98_LOCK,EARLY_FILES
        current={**prior,**s.get(OLD98_LOCK)['body']['changes']}
        self.assertEqual({k for k,v in code_hashes().items() if current[k]!=v},EARLY_FILES)
        self.assertEqual(current.keys(),prior.keys())
        self.assertEqual({k for k,v in current.items() if prior[k]!=v},OLD98_FILES)

    def test_960_resume_and_two_reductions(self):
        root,p,inputs,qs=fixture()
        with tempfile.TemporaryDirectory(dir=BASE/'tests',prefix='add-') as tmp:
            s=fixture_store(Path(tmp))
            original=Sim(root,'wave1')
            original.solved={x['id'] for x in root['index'] if x['domain_rank']>LOSSES[x['domain']]}
            first=Engine(s,root,inputs,qs,'wave1',original,FakePool())
            with self.assertRaises(Amendment):first.run()
            self.assertEqual((first.committed,len(first.snaps),s.get('state/shortfall.json')['N']),(960,120,49))
            immutable={f:sha(s.raw(f)) for d in ('calls','rounds','frozen','state/intents','state/barriers','quota')
                       for f in s.files(d+'/**/*')}
            s.path('state/shortfall.json').rename(s.path('state/archived-shortfall.json'))
            def resume(prev,interrupt=False):
                sim=Sim(p,'wave1');sim.t=prev.now()+3;sim.offset=prev.io.count+prev.io.offset
                sim.solved=original.solved
                e=Engine(s,p,inputs,qs,'wave1',sim,FakePool())
                if interrupt:
                    sim.triggers[13]=lambda:e.interrupt(15)
                    with self.assertRaisesRegex(Block,'signal'):e.run()
                else:e.run()
                self.assertFalse(any(k.startswith('V4M') and '-prefix-' in k for k in sim.sent))
                return e
            interrupted=resume(first,True)
            self.assertEqual(interrupted.samples[-1]['remaining'],4960)
            wave=resume(interrupted)
            self.assertFalse(set(wave.io.sent)&set(interrupted.io.sent))
            self.assertEqual((wave.committed,len(wave.snaps)),(5464,143))
            self.assertEqual(wave.b['body']['deviations'],0)
            self.assertEqual(wave.plan_sha,first.plan_sha)
            self.assertEqual(wave.samples[0]['baseline'],wave.samples[-1]['baseline'])
            self.assertTrue(all(sha(s.raw(f))==digest for f,digest in immutable.items()))
            del first,interrupted,wave
            gc.collect()
            cert=audit(s,p,inputs,qs,'wave1',FakePool())
            self.assertEqual(cert['prefix_cohorts'],{'V4M':120,'V4X':23})
            sim=Sim(p,'wave2')
            sim.t=PREVIOUS_RESET-60000;sim.reset=PREVIOUS_RESET;sim.pct=96
            early=Engine(s,p,inputs,qs,'wave2',sim,FakePool(),prerun=True)
            with self.assertRaisesRegex(Budget,'1 pp safety reserve'):early.run()
            self.assertFalse(sim.open or early.net or early.pending or s.has('state/final.complete.json'))
            self.assertTrue(5464<early.committed<11224)
            stop=check_sha(s.get(s.files('quota/stops/*.json')[-1]),'stop')
            self.assertEqual((stop['code'],stop['sample']),(2,sha(early.samples[-1])))
            paid=set(sim.sent)
            again=Sim(p,'wave2');again.t=sim.t+10
            blocked=Engine(s,p,inputs,qs,'wave2',again,FakePool(),prerun=True)
            blocked.c=early.c;blocked.samples=early.samples
            self.assertRaises(Budget,blocked.prepare_mode)
            self.assertFalse(again.sent)
            del early,blocked
            last=Engine(s,p,inputs,qs,'wave2',Sim(p,'wave2'),FakePool())
            last.run()
            self.assertEqual(last.committed,11224)
            self.assertFalse(paid.intersection(last.io.sent))
            self.assertEqual(last.samples[-1]['baseline']['resets_at'],PREVIOUS_RESET+604800)
            self.assertFalse(any('-prefix-' in k for k in last.io.sent))
            del last
            gc.collect()
            blind=audit(s,p,inputs,qs,'wave2',FakePool())
            self.assertEqual(set(blind['layers']),{'L1','L2','L3'})
            self.assertTrue(blind['partial'] and not blind['completed'])
            cert=audit(s,p,inputs,qs,'final',FakePool())
            layer=s.get(cert['layers']['L4']['file'])
            self.assertTrue(cert['completed'] and cert['synthetic'])
            self.assertEqual(layer['difference_rows'],0)
            self.assertEqual(layer['table_sha_A'],layer['table_sha_B'])
            tables=s.get(cert['path']+'/A_tables.json')
            cohorts={group:tables['sensitivity']['cohort/'+group]['n'] for group in ('V4M','V4X')}
            self.assertEqual(cohorts,{'V4M':49,'V4X':23})
            tag=sha(code_hashes())
            Store().put('tests/expansion-'+tag[:16]+'.json',sealed(dict(code_sha=tag,synthetic=True,prior=960,
                 formal=11224,cohorts=cohorts,differences=0,real_model_calls=0,B=layer['B'])))
            print('SYNTHETIC expansion · 960 retained · 49+23 · 11224 unique formal seats · L1-L4 aligned',flush=True)

class RuntimeAmendment(unittest.TestCase):
    def test_runtime_boundary(self):
        from prepare import runtime_matches,OLD_OS,NEW_OS,RUNTIME_FIRST
        p=dict(macos274_from_segment=RUNTIME_FIRST)
        base=dict(cli='codex-cli 0.177.1',model=MODEL,effort='low',python='3.9.6',synthetic=False,os=OLD_OS)
        new=dict(base,os=NEW_OS)
        self.assertTrue(runtime_matches(p,6,base,new))
        self.assertTrue(runtime_matches(p,7,base,base))
        self.assertFalse(runtime_matches({},6,base,new))
        self.assertFalse(runtime_matches(p,1,new,new))
        self.assertFalse(runtime_matches(p,5,base,new))
        for delta in [dict(os='macOS-27.5-arm64-arm-64bit'),dict(cli='other'),dict(model='other'),
                      dict(effort='high'),dict(python='3.10'),dict(synthetic=True),dict(synthetic=0),dict(extra=1)]:
            self.assertFalse(runtime_matches(p,6,base,dict(new,**delta)))
        self.assertFalse(runtime_matches(p,6,base,{k:v for k,v in new.items() if k!='cli'}))

    def test_resealed_runtime_tamper(self):
        from prepare import RUNTIME_LOCK,META_ARCHIVE
        self.check_resealed(RUNTIME_LOCK,Store().get(META_ARCHIVE+'before.json')['body']['code'],'first_segment',5,'runtime')

    def test_resealed_metadata_tamper(self):
        from prepare import META_LOCK,metadata_evidence
        prior={**metadata_evidence(Store())['code'],**Store().get(META_LOCK)['body']['changes']}
        self.check_resealed(META_LOCK,prior,'real_model_calls',1,'metadata')

    def test_resealed_old98_tamper(self):
        from prepare import OLD98_LOCK
        from prepare import META_LOCK,metadata_evidence
        s=Store()
        prior={**metadata_evidence(s)['code'],**s.get(META_LOCK)['body']['changes'],**s.get(OLD98_LOCK)['body']['changes']}
        self.check_resealed(OLD98_LOCK,prior,'old_wave2',[99,99],'old98')

    def test_resealed_early_tamper(self):
        from prepare import EARLY_LOCK
        self.check_resealed(EARLY_LOCK,code_hashes(),'early_new_reset',1798321790,'early')

    def test_early_reset(self):
        from quota import assess,EARLY_NEW_RESET
        from cost_audit import balance
        from engine import load_records
        s=Store();h=load_records(s,'quota/samples/*.json')[:127]
        c=s.get('locks/C.json');a=h[-1];x=a['sample'];t=timestamp(x['utc'])
        self.assertEqual(EARLY_NEW_RESET,1798321789)
        balance(h,126,a,c,{},s,True)
        self.assertRaises(Block,balance,h,126,dict(a,stop=''),c,{},s,True)
        def gate(z,start=True):
            return assess('wave2',z,h,1840,start,PREVIOUS_RESET)
        y=dict(x,utc=iso(t+100),used_percent=5.0)
        self.assertEqual(gate(y),(x,''))
        r=dict(a,segment=9,reason='startup',sample=y,stop='')
        self.assertEqual(balance(h,127,r,c,{},s),45)
        for off in [-1,1]:
            z=dict(y,resets_at=EARLY_NEW_RESET+off)
            self.assertTrue(gate(z)[1])
            self.assertRaises(Block,balance,h,127,dict(r,sample=z,baseline=z),c,{},s)
        for pct,reason in [(38,'forecast plus 2 pp unavailable'),(49,'1 pp safety reserve'),
                           (50,'net weekly limit'),(65,'absolute weekly limit')]:
            self.assertEqual(gate(dict(y,used_percent=pct))[1],reason)
        h.append(r)
        z=dict(y,utc=iso(t+200),used_percent=6)
        self.assertEqual(gate(z,False),(x,''))
        self.assertEqual(balance(h,128,dict(r,sample=z,reason='credit-or-clock'),c,{},s),44)
        self.assertTrue(gate(dict(z,used_percent=4))[1])

    def check_resealed(self,target,code,field,value,label):
        from prepare import META_LOCK,RUNTIME_LOCK,verified_code,metadata_body,runtime_body
        from unittest.mock import patch
        import prepare
        from prepare import OLD98_LOCK,old98_body,EARLY_LOCK,early_body
        s=Store()
        plan=check_sha(s.get('locks/A.json'),'A')
        qualify=prepare.qualification
        class Overlay(Store):
            def get(self,k):
                return sealed(body) if k==target else super().get(k)
            def files(self,k):
                paths=set(super().files(k))
                if k=='locks/A.*.json':
                    paths.discard(EARLY_LOCK)
                    if target!=EARLY_LOCK:paths.discard(OLD98_LOCK)
                    if target not in (OLD98_LOCK,EARLY_LOCK):paths.discard(META_LOCK)
                    paths.add(target)
                return sorted(paths)
            def raw(self,k):
                if k==target:return (canonical(sealed(body))+'\n').encode()
                return super().raw(k)
        with patch.object(prepare,'qualification',lambda p:'fixture' if p['code']==code else qualify(p)), patch.object(prepare,'code_hashes',lambda:code):
            body={RUNTIME_LOCK:runtime_body,META_LOCK:metadata_body,OLD98_LOCK:old98_body,EARLY_LOCK:early_body}[target](s,plan,code)
            self.assertEqual(verified_code(Overlay(),plan),code)
            body[field]=value
            with self.assertRaisesRegex(Block,label+' amendment mismatch'):
                verified_code(Overlay(),plan)
