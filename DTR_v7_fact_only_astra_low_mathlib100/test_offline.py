import unittest,tempfile,contextlib,io
from unittest.mock import patch
import pilot as p, transport,report,budget
from core import *
from concurrent.futures import ThreadPoolExecutor
from verifier import check_target
Q=read(ROOT/'pool/eligible.json')[0]
def board(r):
    return [({},dict(p.blank(),note=f'private{r}{i}'),
            dict(seat=i,tip=f'TIP{r}{i}',facts={f'L{r}{i}':dict(goal=f'FACT{r}{i}',items=[i])})) for i in p.SEATS]
class Tests(unittest.TestCase):
    def test_inputs(self):
        r2=board(2)
        for r in (3,4,5):
            prev=board(r-1) if r>3 else []
            for i in p.SEATS:
                for a in p.ARMS:
                    data,vis,pub,me,prior=p.request_data(Q,a,r,i,prev,{},r2)
                    text=data['prompt']
                    keep=r==3 and a!=p.ZERO and i==1
                    src=r2 if keep else prev
                    self.assertEqual(me,src[i-1][1] if src else p.blank())
                    self.assertEqual(prior,src[i-1][2] if src else None)
                    if r==3 and a!=p.ZERO:
                        self.assertEqual(data,p.request_data(Q,p.KEEP,r,i,prev,{},r2)[0])
                    seats=[j for j in p.SEATS if src and j!=i and not (a==p.OFF and r>3 and j==1)]
                    self.assertEqual(data['peers'],seats)
                    self.assertEqual(vis,{k:v for j in seats for k,v in src[j-1][2]['facts'].items()})
                    self.assertEqual(set(vis),pub)
                    for j in p.SEATS:
                        self.assertEqual(f'private{r-1}{j}' in text,bool(src and i==j))
                        self.assertEqual(f'FACT{r-1}{j}' in text,j in seats)
                        self.assertEqual(f'TIP{r-1}{j}' in text,j in seats and not (a==p.FACT_ONLY and r>3 and j==1))
                    if r>3 and i!=1 and a==p.FACT_ONLY:
                        self.assertEqual(text,p.request_data(Q,p.KEEP,r,i,prev,{},r2)[0]['prompt'].replace(f'TIP{r-1}1',''))
        self.assertEqual(r2,board(2))
    def test_forward_only(self):
        for rnd in (4,5):
            prev=board(rnd-1)
            def inputs(arm,seat):
                return p.request_data(Q,arm,rnd,seat,prev,{},board(2))
            self.assertEqual(inputs(p.FACT_ONLY,1),inputs(p.OFF,1))
            for seat in (2,3,4):
                data,visible,public,me,prior=inputs(p.FACT_ONLY,seat)
                off,base,ids,own,last=inputs(p.OFF,seat)
                facts=prev[0][2]['facts']
                card=p.card_text(dict(prev[0][2],tip=''))
                self.assertEqual(data['prompt'].replace(card+'\n\n','',1),off['prompt'])
                self.assertEqual((visible,public,me,prior),({**base,**facts},ids|set(facts),own,last))
            prev[0][2]['facts']={}
            for seat in p.SEATS:
                self.assertEqual(inputs(p.FACT_ONLY,seat),inputs(p.OFF,seat))
    def test_stats(self):
        for b,c,v in [(0,0,1),(4,4,1),(6,0,1/32),(1,7,18/256),(0,10,2/1024)]:
            self.assertEqual(report.exact(b,c),v)
            self.assertEqual(report.exact(c,b),v)
        rows=[dict(round=r,seat=i,tokens=r,verified=(r,i)==(4,3),lemma=None,
                   full=dict(ok=True,semantic=['L31'],lexical=['L32']) if (r,i)==(4,3) else None) for r in (3,4,5) for i in p.SEATS]
        m=report.metrics(rows)
        self.assertEqual([m[k] for k in ('win','new','old','only','late','saved_calls','saved_tokens','full 1>N','full N>N')],[1,1,0,1,1,4,20,1,0])
        rows[0]['verified']=True
        self.assertEqual(report.metrics(rows)['only'],0)
    def test_cap(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as d:
            budget.Budget(Path(d),1).reserve()
            with self.assertRaises(ValueError):budget.Budget(Path(d),1).reserve()
    def test_quota(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as d,patch.object(budget,'ROOT',Path(d)):
            b=budget.Budget(Path(d),limit=80)
            for used,age in [(80,0),(45,400),(45,0)]:
                put(Path(d)/'quota7d.json',dict(window_minutes=10080,timestamp=time.time()-age,used_percent=used))
                if used==80 or age:
                    with self.assertRaises(ValueError):b.reserve()
                else:b.reserve()
    def test_inventory(self):
        from inventory import audit
        rows=read(ROOT/'pool/eligible.json')
        audit(rows)
        self.assertEqual(fhash(ROOT/'pool/eligible.json'),(ROOT/'pool/digest').read_text().strip())
    def test_config(self):
        self.assertEqual(p.WIDTH,4)
        self.assertEqual(p.PARAM['model'],'gpt-6.3-astra')
        self.assertEqual(p.PARAM['reasoning_effort'],'low')
        self.assertIn('model_reasoning_effort=low',transport.CMD)
        with patch.object(transport.subprocess,'run',side_effect=TimeoutError) as m:
            with self.assertRaises(TimeoutError):transport.invoke('offline')
            self.assertEqual(m.call_args.kwargs['timeout'],420)
        obj=p.LeanPool()
        self.assertEqual(obj.count,1)
        obj.__exit__()
    def test_balance(self):
        from concurrent.futures import Future
        def pick(labels,n):
            def submit(q):
                f=Future()
                f.set_result(dict(solved=q['id']==0))
                return f
            return [q for q,_ in p.select([dict(id=i,domain=d) for i,d in enumerate(labels)],n,submit)]
        rows=pick(['alg']*51+['num']*25+['fun']*25+['dis']*25,100)
        self.assertEqual(report.Counter(q['domain'] for q in rows),dict.fromkeys(p.DOM,25))
        self.assertEqual([q['id'] for q in pick(['alg']*5+['num','dis','fun','num'],8)],
                         [1,2,5,6,7,8])

    def test_concurrent_health(self):
        import threading
        rows=read(ROOT/'pool/eligible.json')[:8]
        index={q['id']:j for j,q in enumerate(rows)}
        barrier=threading.Barrier(16,timeout=10)
        lock=threading.Lock()
        paths=set()
        solve=p.solve_and_card
        def fake(path,text):
            with lock:
                self.assertNotIn(path,paths)
                paths.add(path)
                ordinal=len(paths)
            if ordinal<=16 or 64<ordinal<=80:barrier.wait()
            x=dict(request_sha=sha(dict(messages=[dict(role='user',content=text)],**p.PARAM)),
                   content='TIP\ncount cases\nNOTE\ncheck\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\nNONE',
                   usage=dict(total_tokens=10),finish='stop')
            put(path,x)
            return dict(x,test_arm=path.parent.name)
        class FakeLean:
            def submit(self,fn,q,r,i,*args):
                arm=args[0]['test_arm']
                def job():
                    result=solve(None,q,r,i,*args)
                    e=result[0]
                    j=index[q['id']]
                    e['verified']=r==3 and (j==0 or (j==1 and arm==p.OFF))
                    if i==1 and (j==0 or r==5 or arm==p.OFF):
                        e['lemma']=dict(ok=True,semantic=[])
                    return result
                return workers.submit(job)
        with tempfile.TemporaryDirectory(dir=ROOT) as d,ThreadPoolExecutor(16) as net,ThreadPoolExecutor(1) as workers,patch.multiple(p,create=True,net=net,lean=FakeLean(),out=Path(d),call=fake),contextlib.redirect_stdout(io.StringIO()):
            put(p.out/'plan.json',dict(pool=rows,arms=list(p.ARMS),n=8))
            p.experiment(rows,8)
            self.assertEqual(len(paths),8*56)
            self.assertEqual(read(p.out/'metrics.json')['health'],dict(floor=6,unanimous=1,split=1,
                domains=dict.fromkeys(p.DOM,2),fact_questions=1,n=8))
            md=(p.out/'report.md').read_text()
            for label in ('地板率','75.00%','四臂全胜','有效分歧','alg 2','FACT 1/8'):
                self.assertIn(label,md)
    def test_pool(self):
        for q in read(ROOT/'pool/eligible.json'):check_target(q)
    def test_resume(self):
        class FakeLean:
            def submit(self,fn,*args):
                return pool.submit(fn,None,*args)
        def fake(path,text):
            if path.exists():return transport.call(path,text)
            sent.append(path)
            x=dict(request_sha=sha(dict(messages=[dict(role='user',content=text)],**p.PARAM)),
                   content='TIP\ncount cases\nNOTE\ncheck\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\nNONE',
                   usage=dict(total_tokens=10),finish='stop')
            put(path,x)
            return x
        sent=[]
        with tempfile.TemporaryDirectory(dir=ROOT) as d,ThreadPoolExecutor(4) as net,ThreadPoolExecutor(1) as pool,patch.multiple(p,create=True,net=net,lean=FakeLean(),out=Path(d),call=fake),contextlib.redirect_stdout(io.StringIO()):
            candidates=read(ROOT/'pool/eligible.json')[:2]
            solve=p.solve_and_card
            def mark_solved(worker,question,*args):
                result=solve(worker,question,*args)
                result[0]['verified']=question==candidates[0]
                return result
            for size in (1,2):
                with patch.object(p,'out',Path(d)/str(size)),patch.object(p,'solve_and_card',mark_solved):
                    put(p.out/'plan.json',dict(pool=candidates[:size],arms=list(p.ARMS),n=size))
                    p.experiment(candidates[:size],size)
                    self.assertEqual(read(p.out/'end.json'),dict(target=size,enrolled=size-1,exhausted=True))
                    self.assertIn(f'筛查 {size} · 实入 {size-1}',(p.out/'report.md').read_text())
                    totals=read(p.out/'metrics.json')['totals']
                    for arm in p.ARMS:self.assertEqual(totals[arm].get('calls',0),12*(size-1))
            sent.clear()
            put(p.out/'plan.json',dict(pool=[Q],arms=list(p.ARMS),n=1))
            p.experiment([Q],1)
            self.assertEqual(len(sent),56)
            arm=p.out/Q['id']/p.FACT_ONLY
            (arm/'r5.json').unlink()
            p.experiment([Q],1)
            p.experiment([Q],1)
            self.assertEqual(len(sent),56)
            (arm/'r5.json').unlink()
            for i in (3,4):(arm/f'r5s{i}.reply').unlink()
            p.experiment([Q],1)
            self.assertEqual(sorted(x.name for x in sent[56:]),['r5s3.reply','r5s4.reply'])
            self.assertEqual((p.out/'report.md').read_text().count('p=1'),3)
            self.assertEqual(read(p.out/'metrics.json')['totals'][p.OFF]['calls'],12)
            with self.assertRaises(ValueError):transport.call(sent[0],'changed')
    def test_transport(self):
        if p.DS:
            with patch.dict(p.PARAM,{},clear=False),contextlib.redirect_stdout(io.StringIO()):
                for mode,cap in [('enabled',8192),('disabled',4096)]:
                    with patch.object(sys,'argv',['pilot.py','--thinking',mode]):
                        p.main()
                        self.assertEqual(p.PARAM['max_tokens'],cap)
                        self.assertEqual(p.PARAM['thinking']['type'],mode)
            return
        with tempfile.TemporaryDirectory(dir=ROOT) as d,patch.object(budget,'active',budget.Budget(Path(d),2)),patch.object(transport,'invoke',side_effect=[TimeoutError(),('ok',{})]) as inv,patch.object(time,'sleep') as sleep:
            f=Path(d)/'test.reply'
            self.assertEqual(transport.call(f,'test'),transport.call(f,'test'))
            self.assertEqual(inv.call_count,2)
            sleep.assert_called_once_with(2)
if __name__=='__main__':unittest.main(verbosity=2)
