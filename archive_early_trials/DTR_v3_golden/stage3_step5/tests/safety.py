"""Independent tests for recovery, stale meters and a fail-closed network switch."""
import sys,os
sys.dont_write_bytecode=True
counts={'network_calls':0,'credential_reads':0}
def deny(event,args):
    if event.startswith('socket.') or event=='subprocess.Popen':
        counts['network_calls']+=1;raise AssertionError('no network or subprocess')
    if event=='open' and isinstance(args[0],str) and args[0].endswith(('.zshrc','auth.json','.env')):
        counts['credential_reads']+=1;raise AssertionError('no credentials')
sys.addaudithook(deny)
from common import *
from ledger import Writer,exclusive,check_live,recorded,sqlitefile,cashmap
from dry_run import Sim,fresh,fixtures,request,denied
import audit_money,transport,sqlite3,contextlib
def test():
    root=fresh('safety');qs=fixtures();io=Sim()
    jobs=[(p,'prefix',1,request(q)) for p,q in list(qs.items())[:3]]
    denied(lambda:transport.Live(ROOT/'live'))
    with exclusive(root):
        w=Writer(root,io,qs)
        try:
            w.start();z=w.dispatch(jobs)
            require(len(z)==3 and len(io.calls)==12 and w.level==2,'load shedding')
            w.cool=0;w.clean=6
            w.dispatch([(p,'prefix',2,[__import__('protocol').fixed_request(q,2,i,__import__('protocol').blank(),[],[])[0]for i in S]) for p,q in list(qs.items())[:1]])
            require(w.level==3,'restore lanes')
            w.align('settle')
            rows,m,b=recorded(w.db,root)
            slots=cashmap(rows,m)
            audit_money.verify(rows,m,b,slots)
            denied(lambda:audit_money.verify(rows,m,b,{k:v+1 for k,v in slots.items()}))
            altered=[*m[:-1],dict(m[-1],total_tokens=m[-1]['total_tokens']+1)]
            denied(lambda:audit_money.verify(rows,altered,b,slots))
            denied(lambda:w.dispatch([(jobs[0][0],'prefix',1,[dict(q,temperature=.9) for q in jobs[0][3]])]))
            io.m['total_calls']+=1;io.m['success_calls']+=1
            denied(lambda:w.align('foreign'))
            require((root/'DISPATCH_STOPPED').exists(),'attribution latch')
        finally:w.close()
    root=fresh('missing');io=Sim(False)
    with exclusive(root):
        w=Writer(root,io,qs);w.start();w.dispatch(jobs[:1]);w.close()
        (root/'answer/1.json').rename(root/'simulated-loss.json')
        w=Writer(root,io,qs)
        try:denied(w.start);require((root/'DISPATCH_STOPPED').exists() and sum(io.calls.values())==4,'lost receipt')
        finally:w.close()
    root=fresh('meter-403');io=Sim(False)
    def cutoff():io.stop.set();raise RuntimeError('test rejection')
    io.meter=cutoff
    with exclusive(root):
        w=Writer(root,io,qs)
        try:denied(w.start);require(read(root/'DISPATCH_STOPPED')['reason']=='meter HTTP 403','meter 403 latch')
        finally:w.close()
    usage=dict(prompt_tokens=400,completion_tokens=60,total_tokens=460,
        prompt_tokens_details=dict(cached_tokens=200),completion_tokens_details=dict(reasoning_tokens=25))
    require(transport.tokens(transport.token_fields(usage))==(200,200,60,25,460),'usage fields')
    denied(lambda:transport.token_fields(dict(usage,completion_tokens_details={})))
    denied(lambda:transport.token_fields(dict(usage,prompt_cache_hit_tokens=250)))
    denied(lambda:transport.token_fields(dict(usage,prompt_tokens_details={})))
    denied(lambda:transport.token_fields(dict(usage,reasoning_tokens=20)))
    require(not any(counts.values()),'nonlocal access')
    put(ROOT/'offline/safety_tests.json',dict(passed=True,meter_403_halted=True,usage_normalization_cases=5,unauthorized_live_denied=True,load_shed_and_recovery=True,
        cash_and_token_tamper_denied=True,drift_denied=True,foreign_usage_stopped=True,ambiguous_delivery_stopped=True,**counts))
    print('PASS: missing receipt, 429 3→2→3, account drift, cash and token tamper, payload drift, no network')
if __name__=='__main__':test()
