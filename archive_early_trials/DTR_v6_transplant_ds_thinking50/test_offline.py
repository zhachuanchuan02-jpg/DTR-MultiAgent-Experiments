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
import core,sys,os,check
import transport
from verifier import Worker,prepare,check_target,lean_version
from binders import args

EXPECTED=['T0_blank_on','T1_lemma_on','T2_idea_on','T3_fail_on','T4_all_off','T5_keep1_on','T6_keep1_fact_only']

class Main50(unittest.TestCase):
    def test_reserve(self):
        pool=p.load_pool()
        seen=[]
        def fake(q,a):
            self.assertEqual(a,'prefix')
            seen.append(q['position'])
            return dict(solved=q['position']<=12)
        class Jobs:
            map=staticmethod(map)
        with patch.object(p,'run',fake):
            chosen=p.screen(pool,Jobs(),50)
            self.assertEqual(seen,list(range(1,63)))
            self.assertEqual([q['position'] for q,s in chosen],list(range(13,63)))
            with self.assertRaisesRegex(ValueError,'exhausted'):p.screen(pool[:55],Jobs(),50)
        for q in pool:prepare(q,'skip')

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
            raw=p.ROOT.parent/'DTR_v6_transplant_astra63_low_ref/pool/hard_pool_180.jsonl'
            src={q['id']:q for q in map(json.loads,raw.read_text().splitlines())}
            pool=p.load_pool()[50:]
            for d in p.DOM:
                item=next(q for q in pool if q['domain']==d)
                proof='exact @'+src[item['id']]['src_name']+' '+' '.join(item['args'])
                result=w.verify(item,proof.strip())
                self.assertTrue(result['ok'],result.get('error'))
                print('verified',d,item['id'])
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


    def test_full_resume_report(self):
        # Real scheduler, serializer and audit. No network or production writes.
        enabled=p.PARAM['thinking']['type']=='enabled'
        self.assertEqual(p.PARAM,dict(model='deepseek/deepseek-v4.1-flash-1214',
            temperature=0.2,max_tokens=8192 if enabled else 4096,
            thinking=dict(type='enabled' if enabled else 'disabled')))
        with tempfile.TemporaryDirectory(dir=p.ROOT) as tmp:
            out=Path(tmp)/'main50'
            out.mkdir()
            if not enabled:
                origin=p.ROOT/'main50'
                for f in origin.iterdir():
                    if f.is_file():(out/f.name).symlink_to(f)
                    elif (f/'prefix').exists():
                        (out/f.name).mkdir()
                        for key in ['prefix']+EXPECTED[:-1]:
                            if (f/key).exists():(out/f.name/key).symlink_to(f/key)
                self.assertEqual(len(check.audit(out,baseline=True)),50)
            calls=[]
            def fake(path,text):
                self.assertTrue(enabled or path.parent.name==p.FACT_ONLY)
                self.assertFalse(path.exists())
                calls.append(path)
                payload=p.canonical(dict(messages=[dict(role='user',content=text)],**p.PARAM))
                content='TIP\nmodelTip\nNOTE\nNONE\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\nNONE'
                usage=dict(prompt_tokens=1,completion_tokens=3,total_tokens=4,completion_tokens_details=dict(reasoning_tokens=2))
                if enabled:
                    body=dict(choices=[dict(message=dict(content=content,reasoning_content='privateTrace'),finish_reason='stop')],usage=usage)
                    obj=transport.receipt(body,payload,1,1)
                else:obj=dict(content=content,request_sha=p.sha(payload),finish='stop',usage=usage,attempt=1)
                p.put(path,obj)
                return obj
            class Serial:
                def submit(self,fn,*args):
                    from concurrent.futures import Future
                    result=Future()
                    result.set_result(fn(None,*args))
                    return result
            def safe_write(path,text):
                self.assertIn(out,path.resolve().parents)
                path.parent.mkdir(exist_ok=True,parents=True)
                path.write_text(text)
            with patch.object(p,'out',out,create=True),patch.object(p,'call',fake),patch.object(p,'lean',Serial(),create=True),patch.object(p,'net',p.ThreadPoolExecutor(4),create=True) as net,patch('builtins.print'),patch.object(core,'write',safe_write),patch.object(p,'write',safe_write),patch.object(p,'output',return_value=out),patch.object(sys,'argv',['report.py','50']):
                with net:
                    p.main(50)
                    self.assertEqual(len(calls),4600 if enabled else 600)
                    self.assertEqual(len(set(calls)),len(calls))
                    with patch.object(p,'call',side_effect=AssertionError('resend')):
                        p.main(50)
                if enabled:
                    self.assertEqual(p.read(out/'overlap.json'),p.metadata()['priority'])
                    reply=p.read(calls[0])
                    self.assertEqual(reply['reasoning_content'],'privateTrace')
                    self.assertEqual(reply['usage']['completion_tokens_details']['reasoning_tokens'],2)
                    self.assertFalse(any('privateTrace' in f.with_suffix('.input').read_text() for f in calls))
                local=out if enabled else out/'t6_extension'
                with patch.object(Path,'write_text',autospec=True,side_effect=redirect_tmp):
                    runpy.run_path(str(p.ROOT/'report.py'))
                report=(local/'report.md').read_text()
                for key in EXPECTED:self.assertIn('|'+key+'|',report)
                for control in ['T0','T5']:
                    for label in ['席1','席2–4并集','总胜题']:
                        self.assertIn('|T6 vs '+control+'|'+label+'|',report)
                if enabled:self.assertIn('9200 tokens',report)

_original_write=Path.write_text
def redirect_tmp(path,text):
    if path.parent!=Path('/tmp'):return _original_write(path,text)
