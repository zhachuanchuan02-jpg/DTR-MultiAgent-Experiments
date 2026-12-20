"""Fast boundary, design, protocol, quota and statistics tests."""
import unittest,tempfile,types,copy
from fixtures import *
from protocol import *
from independent_design import verify_design,independent_enrollment
from events import parse_log,redact,usage,context_status
from quota import *
from host_only import authorize,managed
from verifier import Worker,lean_version,category
from run_stage2 import parse_args
from stats_format import compare,decimal12,F
from replay import parse_again
import stats_a as A,stats_b as B

class DesignTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.p,cls.inputs,cls.qs=make()
    def test_baseline_and_independent_plan(self):
        from prepare import verify_old
        obj=verify_old()
        self.assertEqual(len(obj),3)
        data=prepare_inputs();real=pool_rows()
        z=dict(self.p,index=schedule(real,data['sources']))
        verify_design(z,data)
        check_slots(z['slots'])
        self.assertEqual([s['slot'] for s in z['slots'] if s['repeat']],[6,17,19,30,33,35,41,44,45,46,55,68])
        self.assertTrue(all(type(s['repeat'])==bool and ('repeat' in s['queues'])==s['repeat'] for s in z['slots']))
        self.assertEqual(Counter(x['domain'] for x in z['index']),dict.fromkeys(DOM,30))
        self.assertEqual(len({tuple(x['roles']) for x in z['index']}),4)
        damaged=copy.deepcopy(z);damaged['slots'][0]['order'].reverse()
        self.assertRaises(Block,verify_design,damaged,data)
        configure(data['shield'])
        for q in real.values():
            pv,old,b,origin,clear=start(q,'prefix','prefix',None,None)
            for i in SEATS:
                text,meta,*_=request(q,'prefix','prefix',1,i,pv,old,b,origin,clear,None,None)
                self.assertNotIn(q['id'],text)
                self.assertIn(declaration(q),text)
    def check_path(self,solved,reverse=False):
        done={}
        while True:
            group,enrolled,gaps=accrue(self.p['index'],self.p['slots'],done)
            if not group:break
            self.assertLessEqual(len(group),4)
            for q in reversed(group) if reverse else group:
                self.assertNotIn(q,done)
                done[q]=q in solved
        if not gaps:
            self.assertEqual(independent_enrollment(self.p,done)[1],enrolled)
            self.assertEqual(len(set(enrolled.values())),72)
        return done,enrolled,gaps
    def test_sample_paths(self):
        for n in [72,103,120]:
            solved=solved_ids(self.p,n)
            a=self.check_path(solved)
            self.assertEqual(len(a[0]),n);self.assertFalse(a[2])
            self.assertEqual(a,self.check_path(solved,True))
        done,assigned,gaps=self.check_path(set(self.qs))
        self.assertEqual((len(done),len(gaps)),(120,72))
        fake={q:sealed(dict(solved=True)) for q in done}
        self.assertEqual(gap_table(self.p,fake)['maximum_multiple_6'],0)
        self.assertRaises(Amendment,lock_b,self.p,fake)
        half={x['id'] for x in self.p['index'] if x['rank']<=50}
        shortage=self.check_path(half)
        self.assertEqual(len(shortage[2]),2)
        self.assertEqual(gap_table(self.p,{q:sealed(dict(solved=v)) for q,v in shortage[0].items()})['maximum_multiple_6'],66)
    def test_replacement_keeps_real_domain(self):
        solved={x['id'] for x in self.p['index'] if x['domain']=='alg' and x['domain_rank']<=15}
        done,assignment,gap=self.check_path(solved)
        self.assertEqual((len(done),len(assignment),len(gap)),(87,72,0))
        foreign=[q for n,q in assignment.items() if self.qs[q]['domain']!=self.p['slots'][n-1]['domain']]
        self.assertEqual([self.qs[q]['domain'] for q in foreign],['num','dis','fun'])
        self.assertTrue(all(q not in solved for q in foreign))
    def test_host_boundary(self):
        self.assertTrue(managed())
        self.assertRaises(Block,authorize,types.SimpleNamespace(live=True,dry_run=False,mode='wave1'))
        self.assertRaises(Block,parse_args,['--mode','wave1'])
        self.assertRaises(Block,parse_args,['--dry-run','--mode','wrong'])
        self.assertEqual(parse_args(['--dry-run','--mode','wave2']).mode,'wave2')
        a=argv(False)
        self.assertIn('--ephemeral',a)
        self.assertEqual(argv(True),[x for x in a if x!='--ephemeral'])
        self.assertEqual(a.count('--disable'),11)
        self.assertEqual(a[3],MODEL)
        self.assertNotIn('fast',' '.join(a))
        self.assertTrue(a[-1]=='-' and 'model_reasoning_effort="low"' in a)

class ProtocolTests(unittest.TestCase):
    def setUp(self):
        self.p,self.inputs,self.qs=make()
        configure(dict(self.inputs['shield'],names={'17':[sha('namefromfixture12')]}))
        self.q=next(iter(self.qs.values()))
    def test_marker_grammar(self):
        text='TIP\nok\nNOTE\nfirst\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\n:= by\n  first\n    | rfl\n    | skip'
        a=parse(text)
        self.assertEqual(a,parse_again(text));self.assertTrue(a['compliant'])
        self.assertEqual(a['proof'],'first\n  | rfl\n  | skip')
        self.assertEqual(parse(text+'\nPROOF\nNONE')['proof'],'')
        self.assertFalse(parse(text+'\nNOTE\nlast')['compliant'])
        self.assertEqual(parse(text+'\nNOTE\nlast')['note'],'last')
        self.assertFalse(parse('NOTE\nTIP\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\n')['compliant'])
        self.assertEqual(parse('PROOF\nby by rfl')['proof'],'by rfl')
        self.assertEqual(tactics('simp /- exact /- rfl -/ induction -/ -- apply\nrw'),['simp','rw'])
        self.assertEqual(len(clip('数'*200,160)),160)
        self.assertLessEqual(len(card_text(new_card(1,'数'*800,None,None))),448)
    def test_disclosures(self):
        for text in ['PutnamBench','V4M019','V4X006','contest 2007','/Users/abc/model.lean','../other/private','off3','namefromfixture12']:
            self.assertTrue(suspicious(text),text)
        for tip in ['L11','a ≤ b','Private Lean feedback:\nerror: proof','/Users/name/code.lean','Contest 2019']:
            response=dict(content=f'TIP\n{tip}\nNOTE\nok\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\nrfl',finish=[],request_sha='s')
            old=blank()
            old['own']={'L11':dict(share=False,goal='a ≤ b')}
            row,new,c=solve_and_card(FakeWorker(),self.q,2,1,response,dict(old['own']),set(),old,None)
            self.assertFalse(c['tip'],tip)
    def test_visibility_isolation_and_no_clearing_twice(self):
        slot=next(x for x in self.p['slots'] if x['repeat'])
        q=self.q
        owned=[dict(blank(),last='local attempt',note='private') for _ in SEATS]
        c0=[new_card(i,'C zero '+str(i),None,None) for i in SEATS]
        f=sealed(dict(question=q['id'],target=q['decl_sha'],roles=q['assignment']['roles'],solved=False,private=owned,board=c0))
        for k in range(5):
            first=[]
            for b in ('primary','repeat'):
                for c in ('on','off'):
                    arm=c+str(k)
                    private,board,prev,origin,clear=start(q,b,arm,slot,f)
                    self.assertEqual(sum(not v['note'] for v in private),k)
                    r3=request(q,b,arm,3,1,private,board,prev,origin,clear,origin,slot)
                    self.assertIn('C zero 1',r3[0])
                    self.assertEqual(r3[1]['new_peers'],[])
                    first.append(r3[0])
                    private[0]['note']='local update'
                    for r in (4,5):
                        cards=[new_card(i,f'new tip {i}',None,None) for i in SEATS]
                        req=request(q,b,arm,r,1,private,board,cards,origin,clear,'prior',slot)
                        self.assertEqual(req[1]['new_peers'],[2,3,4] if c=='on' else [])
                        self.assertIn('local update',req[0])
                        self.assertNotIn('new tip 1',req[0])
                        self.assertEqual('new tip 3' in req[0],c=='on')
                    self.assertEqual(f['body']['private'][0]['note'],'private')
            self.assertEqual(len(set(first)),1)
    def test_lean_real_positive_negative_and_dependencies(self):
        self.assertIn('4.33.1',lean_version())
        q=SMALL
        with Worker() as w:
            self.assertTrue(w.verify(q,'rfl')['ok'])
            self.assertFalse(w.verify(q,'exact False.elim')['ok'])
            self.assertFalse(w.verify(q,'exact L11')['ok'])
            for cmd in ['sorry','by admit','native_decide','#eval 1','exact ?_','exact (by sorry)','run_tac pure ()',
                    'rfl\naxiom Bad : False','rfl\nexample : True := by trivial','exact (unsafeCast True.intro)','simp\n#check Nat']:
                self.assertFalse(w.verify(q,cmd)['ok'],cmd)
            self.assertFalse(w.verify(q,'rfl',side=('L11','n = n := by sorry'))['ok'])
            self.assertRaises(Block,check_target,dict(q,goal='False'))
            with self.assertRaises(Block):w.verify(dict(q,type_hash='different'),'rfl')
            out=lambda fact,proof:dict(content=f'TIP\nLook at monotonicity.\nNOTE\nCheck order.\nFACT\nn ≤ n\nJUSTIFY\n{fact}\nPROOF\n{proof}',request_sha='hash',finish=[])
            row,p1,c=solve_and_card(w,q_with_roles(q),1,1,out('exact Nat.le_refl n','rfl'),{},set(),blank(),None)
            self.assertTrue(row['lemma']['ok'] and row['full']['ok'])
            self.assertEqual(row['full']['exact_decl'],q['decl_sha'])
            self.assertNotEqual(row['lemma']['exact_decl'],q['decl_sha'])
            self.assertFalse(c['facts'])
            row,p2,c=solve_and_card(w,q_with_roles(q),2,1,out('exact L11','rfl'),p1['own'],set(),p1,c)
            self.assertEqual(row['lemma']['semantic'],['L11'])
            self.assertFalse(row['shared'])
            v=w.verify(q,'exact L21',p2['own'],side=('L31','n ≤ n'))
            self.assertTrue(v['ok']);self.assertEqual(len(v['items']),3)
            self.assertEqual(v['semantic'],['L21'])
            self.assertFalse(w.verify(q,'exact L21',{})['ok'])
            row2,p3,card=solve_and_card(w,q_with_roles(q),3,1,out('exact L21','rfl'),p2['own'],set(),p2,c)
            self.assertFalse(row2['shared'] or card['facts'])
            pub,private,card=solve_and_card(w,q_with_roles(q),2,2,out('exact Nat.le_refl n','rfl'),{},set(),blank(),None)
            self.assertIn('L22',card['facts'])
            self.assertNotIn('Nat.le_refl',card_text(card))
            check=solve_and_card(w,q_with_roles(q),3,2,out('exact L22','rfl'),card['facts'],{'L22'},private,card)
            self.assertTrue(check[0]['shared'])
            self.assertTrue(w.verify(q,'rfl')['ok'])

def q_with_roles(q):
    return dict(q,assignment={'roles':[1,2,3,4]})

class EventTests(unittest.TestCase):
    def test_worker_timeout_reap_and_restart(self):
        from unittest.mock import Mock,patch,call
        import signal,subprocess
        w=Worker()
        stuck=Mock(pid=123456)
        stuck.wait.side_effect=[subprocess.TimeoutExpired('lean',3),-9]
        w.proc=stuck
        with patch.object(w,'recv',side_effect=TimeoutError('lean timeout')) as recv, \
             patch('verifier.os.killpg') as kill:
            result=w.verify(SMALL,'rfl')
            recv.assert_called_once_with(300)
            kill.assert_called_once_with(stuck.pid,signal.SIGKILL)
        self.assertEqual(stuck.wait.call_args_list,[call(timeout=3),call()])
        stuck.stdin.close.assert_called_once_with()
        stuck.stdout.close.assert_called_once_with()
        self.assertIsNone(w.proc)
        self.assertFalse(result['ok'])
        self.assertEqual((result['error'],category(result)),('lean timeout (300s)','resource'))
        self.assertGreaterEqual(result['seconds'],0)
        # The next verify must cold-start a real, clean Lean process by itself.
        try:
            self.assertTrue(w.verify(SMALL,'rfl')['ok'])
            self.assertIsNot(w.proc,stuck)
        finally:w.close()
        with patch.object(w,'start',side_effect=TimeoutError('startup')):
            self.assertRaises(TimeoutError,w.verify,SMALL,'rfl')

    def test_reconnected_delivery(self):
        raw=jsonwire('t','proof',reconnect=True)
        r=parse_log(raw,0)
        self.assertEqual((context_status(r),r['ok'],r['throttle'],r['retryable']),('delivered',True,True,False))
        self.assertEqual((r['reconnect_events'],r['error_events'],r['agent_messages']),(1,0,1))
        self.assertTrue(parse_log(jsonwire('t','proof'),0,stderr='429')['ok'])
        self.assertFalse(parse_log(raw.replace(RECONNECT.encode(),b'Reconnecting... 2/5'),0)['throttle'])
        start,turn,notice,item,end=raw.splitlines(keepends=True)
        for bad in (dict(type='error',message='429 Too Many Requests'),
                    dict(type='error',message='prefix '+RECONNECT),
                    dict(type='error',error=RECONNECT),
                    dict(type='turn.failed',message=RECONNECT)):
            r=parse_log(start+turn+notice+canonical(bad).encode()+b'\n'+item+end,0)
            self.assertEqual((context_status(r),r['error_events']),('blocked',1))
        for wire in (start+turn+notice+item+item+end,
                     raw.replace(b'"agent_message"',b'"command_execution"'),
                     raw.replace(b'"proof"',b'"  "'),jsonwire('t','proof',0,reconnect=True),
                     jsonwire('t','proof',fields=False,reconnect=True)):
            self.assertEqual(context_status(parse_log(wire,0)),'blocked')
        self.assertEqual(context_status(parse_log(start+turn+notice,1)),'429-no-delivery')
        for wire in (start+turn+notice+item,raw,start+turn+notice.replace(b'429 Too Many Requests',b'timeout')):
            self.assertEqual(context_status(parse_log(wire,1)),'blocked')

    def test_recovered_429_does_not_exhaust_retries(self):
        c=Control()
        for j in range(4):
            c.record(dict(parse_log(jsonwire(str(j),'proof',reconnect=True),0),
                          key='case'+str(j)+'-a3',ended=iso(100+j)))
        self.assertEqual((c.capacity(False),c.lanes(False),c.failures),(8,2,0))
        self.assertGreaterEqual(c.until,163)
        c.checkpoint()
        for expected in (8,12,12,16):
            c.checkpoint()
            self.assertEqual(c.capacity(False),expected)

    def test_bad_logs(self):
        clean=jsonwire('t','ok')
        self.assertIsNone(parse_log(clean,0)['truncated'])
        self.assertTrue(parse_log(clean,0)['ok'])
        for wire in [b'{',clean+b'{\n',clean+clean,jsonwire('t','ok',fields=False),b'',
                clean+b'{"type":"item.completed","item":{"type":"mcp_tool_call"}}\n',
                clean+b'{"type":"unknown.future"}\n',clean.replace(b'"agent_message"',b'"command_execution"')]:
            self.assertFalse(parse_log(wire,0)['ok'])
        self.assertFalse(parse_log(clean,0,True)['retryable'])
        self.assertFalse(parse_log(clean,1,False,'429')['retryable'])
        self.assertTrue(parse_log(jsonwire('t','',err='429 Too Many Requests'),429)['retryable'])
        self.assertFalse(parse_log(jsonwire('t','',err='429 timeout'),429)['retryable'])
        self.assertEqual(parse_log(jsonwire('t','',err='429 retry after 89 seconds'),429)['retry_after'],89)
        self.assertIsNone(usage(dict(input_tokens=1,cached_input_tokens=2,output_tokens=1,reasoning_output_tokens=1)))
        for bad in [True,-1,12.5]:
            self.assertIsNone(usage(dict(input_tokens=10,cached_input_tokens=1,output_tokens=9,reasoning_output_tokens=bad)))
        self.assertNotIn('EXAMPLE',redact('Bearer EXAMPLE'))
    def test_window_boundaries(self):
        for mode,(delta,limit) in LIMITS.items():
            base=dict(used_percent=1,utc=iso(PREVIOUS_RESET+200),resets_at=PREVIOUS_RESET+604800,short=[])
            if mode=='wave1':base.update(utc=iso(PREVIOUS_RESET-300000),resets_at=PREVIOUS_RESET)
            first=[dict(mode=mode,sample=base)]
            def take(v):
                return assess(mode,dict(base,utc=iso(timestamp(base['utc'])+5),used_percent=v),first,0,False,PREVIOUS_RESET)
            self.assertEqual(take(delta+1)[1],'net weekly limit')
            self.assertEqual(take(limit)[1],'absolute weekly limit')
            self.assertEqual(take(delta)[1],'1 pp safety reserve')
            self.assertEqual(take(0)[1],'same-window decrease')
            self.assertEqual(take(5)[0],base)
        c=Control()
        c.record(dict(key='one-a0',ended=iso(),retryable=True,retry_after=45))
        self.assertEqual(c.capacity(False),12)
        c.record(dict(key='two-a0',ended=iso(),retryable=True,retry_after=45))
        self.assertEqual((c.capacity(False),c.lanes(False)),(8,2))
        c.checkpoint();c.checkpoint();self.assertEqual(c.capacity(False),8)
        c.checkpoint();self.assertEqual(c.capacity(False),12)
        c.checkpoint();c.checkpoint();self.assertEqual(c.capacity(False),16)
        self.assertEqual(c.capacity(True),8)


    def test_heartbeat_thread_only(self):
        from host_only import thread_reading
        tid='fixture-thread'
        t=PREVIOUS_RESET-3600
        meta=canonical(dict(type='session_meta',payload=dict(id=tid))).encode()
        def log(when,pct):
            return canonical(dict(timestamp=iso(when),payload=dict(type='token_count',rate_limits=dict(
                limit_id='codex',primary=dict(window_minutes=300,used_percent=40,resets_at=t+60),
                secondary=dict(window_minutes=10080,used_percent=pct,resets_at=PREVIOUS_RESET))))).encode()
        rows=[meta,log(t-9,1),log(t+1,15),log(t+2,16),log(t+6,17)]
        got=thread_reading(rows,tid,t,t+3,'k')
        self.assertEqual(got['used_percent'],16)
        check_sample(got,dict(ok=True,thread=tid,key='k',started=iso(t),ended=iso(t+3)))
        self.assertEqual(got['short'][0]['window_minutes'],300)
        self.assertRaises(Block,thread_reading,rows,'other',t,t+3,'k')
        self.assertIsNone(thread_reading(rows[1:],tid,t,t+3,'k'))
        self.assertIsNone(thread_reading(rows,tid,t+20,t+21,'k'))
        self.assertTrue(timestamp('2026-12-16T01:00:00.123456789Z')>0)

    def test_four_resident_lean_workers(self):
        from verifier import LeanPool
        import threading
        gate=threading.Barrier(4)
        def example(w):
            gate.wait(timeout=120)
            return w.proc.pid,w.verify(SMALL,'rfl')['ok'],w.verify(SMALL,'exact False.elim')['ok']
        with LeanPool() as pool:
            tasks=[pool.submit(example) for _ in range(4)]
            rows=[x.result() for x in tasks]
            self.assertEqual(len({x[0] for x in rows}),4)
            self.assertTrue(all(good and not bad for _,good,bad in rows))

class StatTests(unittest.TestCase):
    def test_statistics(self):
        a=[1]*5;b=[0]*5
        for fn,both in [(A.cell,A.intersection),(B.table,B.test_both)]:
            m=fn(a,b);t=fn(a,a)
            self.assertEqual((m['b'],m['d'],m['p']),(5,0,F(1,32)))
            self.assertEqual(t['p'],1)
            self.assertFalse(both(m,t)['passed'])
            self.assertEqual(both(m,t)['p'],1)
            self.assertTrue(both(m,m)['passed'])
        p={str(i):F(i,1000) for i in range(1,7)}
        self.assertEqual(A.holm(p),B.adjust(p))
        self.assertEqual(list(A.holm(p).values()),sorted(A.holm(p).values()))
        self.assertEqual(decimal12(F(1,2*10**12)),'0.000000000000')
        self.assertEqual(decimal12(F(3,2*10**12)),'0.000000000002')
        a=dict(tactics=[],action=None,error=None)
        self.assertTrue(all(x is None for x in A.strategy_pair(a,a).values()))
        rows=[dict(slot=j+1,domain=DOM[j%4],y=[0,1,int(j%3==0),0,0]+[0]*5) for j in range(72)]
        swap=[dict(row,y=row['y'][5:]+row['y'][:5]) for row in rows]
        for method in (A.paired_boot,B.reweight):
            _,_,_,one=method(rows,{},80)
            _,_,_,other=method(swap,{},80)
            self.assertEqual(one['20']['estimate'],-other['20']['estimate'])
            self.assertTrue(one['10']['degenerate'] and one['10']['p']==1)
        self.assertEqual(A.paired_boot(rows,{},80),B.reweight(rows,{},80))
        self.assertEqual(compare(dict(a=1),dict(a=0))[0]['path'],'/a')
    def test_ancestor_and_budget_censoring(self):
        rows=[dict(win=int(j==5),usage={'cost':1},started=j,verified_at=j+1) for j in range(12)]
        rows[0]['usage']['cost']=12
        self.assertEqual(A.hit(rows,'cost',5,'seat'),[0,0])
        rows[0]['usage']=None
        self.assertEqual(A.hit(rows,'cost',5,'seat'),[0,1])
        rows[0]['usage']={'cost':1}
        rows[4]['usage']['cost']=10
        self.assertEqual(A.hit(rows,'cost',5,'seat'),[1,1])
        self.assertEqual(A.hit(rows,'cost',14,'arm'),[0,0])
        self.assertEqual(A.hit(rows,'cost',15,'arm'),[1,1])
        self.assertEqual(A.hit(rows,'cost',15,'round'),[0,0])
        self.assertEqual(A.hit(rows,'cost',None,'arm'),[1,1])
        self.assertEqual(len(A.paths(rows)['round']),8)
        for m in ('seat','round','arm'):
            for z in (None,5,14,15,17):
                self.assertEqual(tuple(A.hit(rows,'cost',z,m)),B.budget_hits(rows,[],'cost',m,z))

class MetadataWarningTests(unittest.TestCase):
    def test_exact_pre_turn_only(self):
        from prepare import META_KEY
        from cost_audit import independent_read
        s=Store()
        a,b,c,d,e=[strict_load(x) for x in s.raw('calls/'+META_KEY+'/events.jsonl').splitlines()]
        def raw(rows):return '\n'.join(map(canonical,rows)).encode()
        rc=parse_log(raw([a,b,c,d,e]),0)
        self.assertTrue(rc['ok'] and rc['usage_complete'] and rc['text'].strip()=='OK')
        self.assertEqual((rc['metadata_warnings'],rc['tools']),(1,[]))
        for rows in ([a,c,b,d,e],[a,b,b,c,d,e],[b,a,c,d,e],[a,b,d,c,e],
                     [a,b,c,dict(b,item={'type':'tool_call'}),d,e],
                     [a,b,c,dict(type='tool_call'),d,e],[a,b,c,d,dict(e,usage={})],
                     [a,dict(b,type='item.started'),c,d,e],[a,dict(b,model='other'),c,d,e],
                     *([a,dict(b,item=dict(b['item'],message=m)),c,d,e]
                       for m in ['failure','',b['item']['message']+' ',b['item']['message'].replace('astra','other')])):
            self.assertFalse(parse_log(raw(rows),0)['ok'])
        self.assertFalse(parse_log(raw([a,b,c,d,e]),1)['ok'])
        self.assertFalse(parse_log(raw([a,b,c,d,e]),0,True)['ok'])
        with self.assertRaises(Block):independent_read(s,META_KEY,dict(rc,metadata_warnings=2,status='delivered'))

    def test_offline_receipt(self):
        from prepare import metadata_evidence,META_KEY,META_RECEIPT,META_ARCHIVE,META_STOP
        from cost_audit import independent_read
        s=Store();metadata_evidence(s)
        old=s.get(META_ARCHIVE+META_RECEIPT+'.orig')
        self.assertEqual((old['ok'],old['status'],old['tools']),(False,'blocked',[[1,'error']]))
        folder='calls/'+META_KEY+'/'
        parsed=parse_log(s.raw(folder+'events.jsonl'),old['exit_code'],old['timeout'],s.raw(folder+'stderr.txt').decode())
        rc=s.get(META_RECEIPT)
        self.assertEqual(rc,{**old,**parsed,'status':context_status(parsed)})
        self.assertEqual(independent_read(s,META_KEY,rc)['total_tokens'],6477)
        self.assertEqual(check_sha(s.get(META_STOP),'stop')['reason'],'auxiliary failure '+META_KEY)
        class Tamper(Store):
            def raw(self,k):return super().raw(k)+(b' ' if k==META_STOP else b'')
        with self.assertRaises(Block):metadata_evidence(Tamper())
