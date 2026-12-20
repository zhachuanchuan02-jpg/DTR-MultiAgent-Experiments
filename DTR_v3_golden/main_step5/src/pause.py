"""Temporary non-final traffic stop. No reactivation. Independently test all dispatch families offline."""
from common import *
import fcntl,contextlib,socket,urllib.request as ur
from unittest.mock import patch
import ledger,ledger_checked,ledger_receipts,engine,engine_checked,engine_steady,engine_both,engine_receipts,engine_cooldown,single_missing
BASE=ROOT/'checkpoint_22214';OUT=BASE/'analysis';V=BASE/'audit'
def stop():
    require(not (ROOT/'MAIN_STEP5_CLOSED').exists() and not (EV/'inference_complete.json').exists(),'not temporary')
    BASE.mkdir(exist_ok=True);V.mkdir(exist_ok=True);OUT.mkdir(exist_ok=True)
    with (LOG/'invocation.lock').open('a') as fd,(LOG/'dispatch.lock').open('a') as fd2:
        for handle in (fd,fd2):fcntl.flock(handle,fcntl.LOCK_EX|fcntl.LOCK_NB)
        d=dbopen()
        require(not d.execute("select 1 from seats where status not in ('ok','failed')").fetchone(),'unresolved')
        tot=d.execute('select n,f,total from totals').fetchone()
        require(tuple(tot)==(22214,98,57699492),'changed checkpoint')
        g=read(EV/'gateway_22312.json')
        require(g['frozen_as_of']==22312 and g['added_success']==0,'403 not reconciled')
        marker=dict(status='DISPATCH_STOPPED',reason='HTTP 403. Waiting on provider access. Not a completed run.',at=rows(LOG/'stops.jsonl')[-1]['utc'],temporary=True,
            gate=False,valid=tot[0],attempts=tot[0]+tot[1],missing=22720-tot[0],stage3=0,probe=0,plan=fhash(DATA/'plan.json'),schedule=fhash(DATA/'selection.json'),
            ledger=fhash(LOG/'main.sqlite'),cost=fhash(LOG/'cost.jsonl'),receipt=fhash(EV/'gateway_22312.json'))
        put(ledger.STOP,marker,locked=True);put(BASE/'STOP_RECORD.json',marker,locked=True)
        with contextlib.ExitStack() as st:
            hooks=[st.enter_context(patch.object(obj,key,side_effect=AssertionError('blocked network'))) for obj,key in (
                (socket,'getaddrinfo'),(socket.socket,'connect'),(socket.socket,'connect_ex'),(ur,'build_opener'),(ur,'urlopen'),(ledger.bill,'credential'))]
            def denied(fn,*args):
                try:fn(*args)
                except (ledger.BudgetStop,ledger_checked.BudgetStop,ledger_receipts.BudgetStop) as exc:require(str(exc)=='DISPATCH_STOPPED','wrong condition')
                else:raise AssertionError('unprotected route')
            entries=[]
            for module in (engine,engine_checked,engine_steady,engine_both,engine_receipts,engine_cooldown):
                for name in ('launch','validate'):
                    denied(getattr(module,name));entries.append(module.__name__+'.'+name)
            for module in (ledger,ledger_checked,ledger_receipts):
                denied(module.Guard().__enter__);denied(module.boundary)
                entries.extend([module.__name__+'.guard',module.__name__+'.boundary'])
            denied(engine_cooldown.Guard().__enter__);denied(single_missing.run);denied(single_missing.One().__enter__)
            entries.extend(['engine_cooldown.guard','single_missing.run','single_missing.guard'])
            k=0
            for r in d.execute('select request from seats'):
                for impl in (ledger,ledger_checked,ledger_receipts):denied(impl.dispatch,None,None,json.loads(r[0]))
                k+=1
            require(k==marker['attempts'] and not any(x.called for x in hooks),'access attempt')
        d.close()
        put(OUT/'NetworkDenial.json',dict(status='DISPATCH_STOPPED',final=False,attempts=k,blocked=entries,dispatch_tests=3*k,network_calls=0,credential_access=0,stop=fhash(ledger.STOP)),locked=True)
        print('dispatch paused',k,'recorded requests',3*k,'offline denials',len(entries),'routes')
if __name__=='__main__':stop()
