"""Offline test of the *temporary* stop on existing barriers, with hard tripwires.
No single-seat module is imported, run or granted an exception. No guard is faked.
"""
from recovery_barriers import *
import importlib, ast, contextlib, socket, subprocess, sqlite3, tempfile
import urllib.request as url
from unittest.mock import patch
import ledger,ledger_checked,ledger_receipts
LEDGERS=(ledger,ledger_checked,ledger_receipts)
EXC=tuple(z.BudgetStop for z in LEDGERS)
def messages():
    qmap=read(DATA/'plan.json')['body']['questions']
    for p,a in all_experiments():
        q=qmap[p];pre=a=='prefix'
        if pre:
            memory=[replay.blank() for i in S];frozen=[]
        else:
            st=read(DATA/'frozen'/(p+'.json'))['body'];frozen=st['board']
            reset=selection_map[p]['mask_order'][:int(a[-1])]
            memory=[replay.blank() if i in reset else x for i,x in enumerate(st['priv'],1)]
        board=[]
        for r in ([1,2] if pre else [3,4,5]):
            path=folder(p,a)/f'{r}.json'
            if not path.exists():break
            b=read(path)['body']
            for i in S:
                live=[x for x in board if x['seat']!=i] if r>3 and core(a).startswith('on') else []
                msg,_,_=replay.request(q,r,i,memory[i-1],board if pre else frozen,live,a.startswith('rep_'))
                require(sha(msg)==b['events'][i-1]['req_sha'],'request mismatch')
                yield msg
            memory=b['priv'];board=b['board']
def test():
    require(ledger.STOP.is_file() and read(ledger.STOP)['temporary'] and not ledger.CLOSED.exists(),'requires a real temporary stop')
    only=ROOT/'src/single_missing.py'
    require(fhash(only)==read(EV/'one_seat_policy.json')['source'],'unexpected single-seat source')
    mod=ast.parse(only.read_text())
    fn=next(x for x in mod.body if isinstance(x,ast.FunctionDef) and x.name=='run')
    cls=next(x for x in mod.body if isinstance(x,ast.ClassDef) and x.name=='One')
    require([ast.unparse(x) for x in fn.body[:2]]==['ledger.boundary()', 'engine.validate()'],'guard changed')
    require([ast.unparse(x) for x in cls.bases]==['engine.Guard'] and all(getattr(x,'name',None)!='__enter__' for x in cls.body),'inherited guard changed')
    require(any(isinstance(x,ast.Import) and {(a.name,a.asname) for a in x.names}>={('ledger_receipts','ledger'),('engine_cooldown','engine')} for x in mod.body),'guard bindings changed')
    denied=[];count=0
    def check(fn,*args):
        try:fn(*args)
        except EXC as x:require(str(x)=='DISPATCH_STOPPED','wrong reason')
        else:raise AssertionError('missing stop')
    with contextlib.ExitStack() as stack:
        hooks=[stack.enter_context(patch.object(o,name,side_effect=AssertionError('IO attempted'))) for o,name in
            ((socket,'getaddrinfo'),(socket.socket,'connect'),(socket.socket,'connect_ex'),(url,'build_opener'),(url,'urlopen'),
             (ledger.bill,'credential'),(subprocess,'Popen'),(sqlite3,'connect'))]
        for tag in ('engine','engine_checked','engine_steady','engine_both','engine_receipts','engine_cooldown'):
            m=importlib.import_module(tag)
            for nm in ('launch','validate'):
                check(getattr(m,nm));denied.append(tag+'.'+nm)
            check(m.Guard().__enter__);denied.append(tag+'.Guard')
        for m in LEDGERS:
            check(m.boundary);denied.append(m.__name__+'.boundary')
            check(m.Guard().__enter__);denied.append(m.__name__+'.Guard')
        # Only the launchers' empty lock/log sinks are private. All guards read the actual marker.
        for tag in ('continue_batch','resume_checked','resume_steady','resume_both','resume_receipts','resume_cooldown'):
            m=importlib.import_module(tag)
            with tempfile.TemporaryDirectory(dir=OUT) as d, patch.object(m,'LOG',Path(d)):
                try:m.main()
                except ValueError as x:require(str(x)=='closed','wrong launcher reason');denied.append(tag)
                else:raise AssertionError('launcher did not stop')
        for payload in messages():
            for m in LEDGERS:check(m.dispatch,None,None,payload)
            count+=1
        require(not any(h.called for h in hooks) and count==read(DR/'replay.json')['events'],'tripwire violation')
    put(OUT/'StopTest.json',dict(gate=False,state='DISPATCH_STOPPED',marker=fhash(ledger.STOP),tested=denied,
       blocked_request_bodies=count,offline_denial_tests=count*len(LEDGERS),db_connections=0,network_calls=0,credentials=0,
       single_missing='static only, never imported or run',database_closure_verified=False))
    print('Temporary guard PASS',len(denied),count,count*len(LEDGERS))
if __name__=='__main__':
    selection_map=selection()['allocation'];test()
