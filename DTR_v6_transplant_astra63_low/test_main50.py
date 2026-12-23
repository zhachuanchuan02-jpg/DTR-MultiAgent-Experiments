import unittest
import runpy
import threading
from unittest.mock import patch
import tempfile
import subprocess
from collections import Counter
import json
from pathlib import Path
from copy import deepcopy
import pilot as p
import hard_pool as hp
import transport
from verifier import Worker,prepare,check_target,lean_version
from binders import args

EXPECTED=['T0_blank_on','T1_lemma_on','T2_idea_on','T3_fail_on','T4_all_off','T5_keep1_on','T6_keep1_fact_only']

class Main50(unittest.TestCase):
    def test_pool(self):
        rows=hp.load_pool()
        self.assertEqual(Counter(q['domain'] for q in rows),dict.fromkeys(p.DOM,45))
        self.assertEqual([q['position'] for q in rows],list(range(1,181)))
        self.assertEqual(len(hp.history_paths()),13)
        for k in ('id','name','decl_sha','type_hash'):
            def values(q):
                return {str(q[x]) for x in (('name','src_name') if k=='name' else [k]) if q.get(x)}
            old={v for f in hp.history_paths() for line in f.read_text().splitlines()
                 for row in [json.loads(line)] for obj in (row,row.get('static'),row.get('check'))
                 if isinstance(obj,dict) for v in values(obj)}
            new={v for q in rows for v in values(q)}
            self.assertEqual(len(new),180)
            self.assertFalse(new & old)
        for q in rows:
            check_target(q)
            self.assertIsNotNone(args(q['binders']))
            self.assertGreaterEqual(q['proof_chars'],1500)
            proof=p.read(hp.cache_path(q))
            self.assertEqual(proof['type_hash'],q['type_hash'])
            self.assertEqual(set(proof['checks']),set(hp.TACTICS))
        with tempfile.TemporaryDirectory(dir=p.ROOT) as t:
            folder=Path(t)/'main50'
            plan=p.plan(folder)
            self.assertEqual(p.read(folder/'plan.json')['arms'],EXPECTED)
            self.assertEqual(len(plan),180)
            self.assertTrue(all('src_name' not in q for q in plan))

    def test_inputs(self):
        self.assertEqual(p.ALL,EXPECTED)
        q=dict(p.SMALL,assignment=dict(roles=list(p.SEATS)))
        def cards(r):
            result=[]
            for i in p.SEATS:
                f=f'L{r}{i}'
                fact=dict(id=f,goal=f'n + {i} = n + {i}',share=True)
                me=dict(p.blank(),note=f'private{r}{i}',own={f:fact})
                result.append(({},me,dict(seat=i,tip=f'strategy{r}{i}',facts={f:fact})))
            return result
        r2=cards(2)
        snap=dict(notes=dict(lemma=r2[0][1]['own'],idea=['hintXYZ'],fail=['failXYZ']))
        for r in (3,4,5):
            prev=[] if r==3 else cards(r-1)
            original=deepcopy((prev,r2,snap))
            for i in p.SEATS:
                requests=[]
                for j,a in enumerate(EXPECTED):
                    data,vis,pub,me,prior=p.request_data(q,a,r,i,prev,snap,r2)
                    requests.append(data)
                    keep=r==3 and i==1 and j>=5
                    src=r2 if keep else prev
                    others=[k for k in p.SEATS if k!=i and src and j!=4]
                    self.assertEqual(data['peers'],others)
                    self.assertEqual(prior,src[i-1][2] if src else None)
                    if src:self.assertEqual(me,src[i-1][1])
                    elif i!=1 or j in (0,5,6):self.assertEqual(me,p.blank())
                    else:
                        self.assertEqual(me['own'],snap['notes']['lemma'] if j in (1,4) else {})
                        self.assertEqual('hintXYZ' in me['note'],j in (2,4))
                        self.assertEqual('failXYZ' in me['note'],j in (3,4))
                    self.assertEqual(pub,{f'L{r-1}{k}' for k in others})
                    self.assertEqual(set(vis),pub|set(me['own']))
                    for k in p.SEATS:
                        masked=j==6 and r>=4 and i!=1 and k==1
                        self.assertEqual(f'strategy{r-1}{k}' in data['prompt'],k in others and not masked)
                        self.assertEqual(f'L{r-1}{k} : n + {k} = n + {k} [verified]' in data['prompt'],k in others)
                        self.assertEqual(f'private{r-1}{k}' in data['prompt'],bool(src) and i==k)
                    self.assertEqual((prev,r2,snap),original)
                expected=deepcopy(requests[5])
                if r>=4 and i!=1:expected['prompt']=expected['prompt'].replace(f'strategy{r-1}1','')
                self.assertEqual(requests[6],expected)
                if r==3 and i!=1:self.assertTrue(all(x==requests[0] for x in requests))

    def test_worker(self):
        print(lean_version(),flush=True)
        with Worker() as w:
            for q in hp.load_pool()[:4]:
                good=w.verify(q,hp.witness(q))
                self.assertTrue(good['ok'],good.get('error'))
                job=prepare(q,'skip')
                job['items'][0]['body']='  sorry'
                bad=w.raw(job)
                self.assertFalse(bad['ok'])
                self.assertEqual(bad['error'],'untrusted placeholder')
                print(q['domain'],q['id'],'ok, sorry rejected',flush=True)
            q=dict(p.SMALL,assignment=dict(roles=list(p.SEATS)))
            for r in (3,4):
                prev=[]
                for i in p.SEATS:
                    content=f'TIP\nStrategyXYZ{i}\nNOTE\nremember\nFACT\nn + {i} = n + {i}\nJUSTIFY\nrfl\nPROOF\nNONE'
                    prev.append(p.solve_and_card(w,q,r,i,dict(content=content,request_sha=p.sha(content),finish='stop'),{},set(),p.blank(),None))
                with tempfile.TemporaryDirectory(dir=p.ROOT) as t:
                    path=Path(t)/f'r{r}.json'
                    p.put(path,dict(items=prev))
                    before=path.read_bytes()
                    for i in (2,3,4):
                        data,vis,*_=p.request_data(q,p.FACT_ONLY,r+1,i,prev,{},[])
                        f=Path(t)/f'r{r+1}s{i}.input'
                        p.put(f,data)
                        text=p.read(f)['prompt']
                        self.assertNotIn('StrategyXYZ1',text)
                        self.assertIn(f'L{r}1 : n + 1 = n + 1 [verified]',text)
                        self.assertIn(f'L{r}1',vis)
                        for k in (2,3,4):
                            if k!=i:self.assertIn(f'StrategyXYZ{k}',text)
                    self.assertEqual(path.read_bytes(),before)
                    self.assertEqual(p.canonical(prev),p.canonical(p.read(path)['items']))

    def test_report_layout(self):
        # Exercise rendering with in-memory synthetic records, never write production reports.
        import sys
        ids=[f'fixture{i}' for i in range(50)]
        out=p.ROOT/'main50'
        meta=dict(arms=EXPECTED,pool=[dict(id=k,domain=p.DOM[j%4]) for j,k in enumerate(ids)])
        def fixture(path):
            if path.name=='plan.json':return meta
            if path.name=='snapshot.json':return dict(notes=dict(lemma={},idea=[],fail=[]))
            if path.name in ('clock.json','suffix.json'):return dict(start=0)
            if path.name=='end.json':return dict(end=1)
            if path.suffix=='.reply':return dict(usage=dict.fromkeys(['prompt_tokens','completion_tokens','total_tokens'],1),attempt=1,finish='stop')
            return dict(items=[(dict(verified=False,lemma=None,quarantined=False,attempted=False),{}, {})]*4)
        def files(path,pattern):
            if pattern.endswith('.reply'):return iter([out/'prefix/a.reply']*400+[out/'T0_blank_on/a.reply']*4200)
            if pattern.endswith('snapshot.json'):return iter([out/k/'prefix/snapshot.json' for k in ids])
            return iter([])
        with patch('builtins.print'), patch.object(sys,'argv',['report.py','50']), patch('check.audit',return_value=ids), \
             patch.object(p,'read',fixture), patch.object(p,'put'), patch.object(p,'write') as local, \
             patch.object(Path,'glob',files), patch.object(Path,'write_text',autospec=True) as tmp:
            runpy.run_path(str(p.ROOT/'report.py'))
            path,text=local.call_args.args
            self.assertEqual(path,out/'report.md')
            tmp.assert_called_once_with(Path('/tmp/dtr_v6_transplant_astra63_main50_report.md'),text)
            for a in EXPECTED:self.assertIn('|'+a+'|',text)

    def test_guard(self):
        subprocess.run(['bash','-n','run.sh'],check=True)
        with tempfile.TemporaryDirectory(dir=p.ROOT) as t,patch.object(transport,'STOP',threading.Event()):
            path=Path(t)/'telemetry.jsonl'
            for percent in [89.9,90]:
                p.put(path,dict(type='token_count',payload=dict(rate_limits=dict(primary=dict(window_minutes=10080,used_percent=percent)))))
                if percent<90:self.assertEqual(p.guard(path.parent),percent)
                else:
                    with self.assertRaises(SystemExit):p.guard(path.parent)
                    self.assertTrue(transport.STOP.is_set())
        print('7d used_percent',p.guard(),flush=True)

if __name__=='__main__':unittest.main()
