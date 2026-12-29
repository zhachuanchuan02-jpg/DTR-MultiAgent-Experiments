"""Stop marker, quiet cost-only reconciliation, irreversible second gate and network tripwire."""
from base import *
import sqlite3,fcntl,contextlib,sys,socket
import urllib.request as ur
from unittest.mock import patch
import ledger,engine,gateway
def check():
    require(ledger.CLOSED.is_file() and ledger.STOP.is_file(),'close markers')
    denial=[]
    # Exercise existing, correctly formed payloads under a tripwire that catches even DNS.
    with contextlib.ExitStack() as s:
        hooks=[]
        for obj,k in ((socket,'getaddrinfo'),(socket.socket,'connect'),(socket.socket,'connect_ex'),(ur,'build_opener'),(ur,'urlopen'),(ledger.bill,'credential')):
            hooks.append(s.enter_context(patch.object(obj,k,side_effect=AssertionError('network or credentials reached'))))
        c=sqlite3.connect(ledger.DB.as_uri()+'?mode=ro&immutable=1',uri=True)
        require(c.execute("select v from state where k='closed'").fetchone()[0]=='PROBE_CLOSED','SQLite latch')
        xs=c.execute("select distinct p,arm,r,i,request from seats where status='ok' order by id").fetchall()
        c.close()
        for name,call in [('engine',engine.launch),('gateway_resume',gateway.resume),('guard',ledger.Guard().__enter__),('gateway_guard',gateway.GatewayGuard().__enter__),('boundary',ledger.boundary)]:
            try:call()
            except ledger.BudgetStop as e:require(str(e)=='PROBE_CLOSED','reason');denial.append(name)
            else:raise AssertionError('fail open')
        n=0
        for p,a,r,i,req in xs:
            try:ledger.dispatch(None,None,json.loads(req))
            except ledger.BudgetStop as e:require(str(e)=='PROBE_CLOSED','reason');n+=1
            else:raise AssertionError('seat fail open')
        require(all(not h.called for h in hooks) and n>0,'entered network')
    proof=dict(rejected=denial,blocked_payloads=n,credentials=0,network_calls=0,marker=fhash(ledger.CLOSED),stop=fhash(ledger.STOP),sqlite_closed=True)
    put(AUDIT/'network_denials.json',proof,locked=True);print('denied without network',len(denial)+n)
def close():
    require(ledger.STOP.is_file() and (EV/'inference_complete.json').is_file(),'inference still open')
    if ledger.CLOSED.exists():return check()
    with (LOG/'dispatch.lock').open('a') as handle:
        fcntl.flock(handle,fcntl.LOCK_EX|fcntl.LOCK_NB)
        db=ledger.connect()
        proof=read(EV/'inference_complete.json')
        s=read(DATA/'selection.json')
        n=128+72*len(s['selected'])
        require(proof['valid']==n and proof['selection']==fhash(DATA/'selection.json'),'unsealed selection')
        require(db.execute('PRAGMA integrity_check').fetchall()[0][0]=='ok' and not db.execute('PRAGMA foreign_key_check').fetchall(),'db integrity')
        require(db.execute("select count(*) from seats where status='ok'").fetchone()[0]==n,'missing seats')
        require(not db.execute("select 1 from seats where status not in ('failed','ok')").fetchone(),'unresolved send')
        base=json.loads(db.execute('select body from meters order by id limit 1').fetchone()[0])
        stable=[]
        for delay in (0,12,25,50,90,150):
            if delay:time.sleep(delay)
            x=ledger.meter('close.'+str(len(stable)+1))
            stable.append(x)
            with ledger.tx(db):
                k=db.execute('insert into meters (utc,label,used,body) values(?,?,?,?)',(x['utc'],x['label'],x['used'],canonical(x))).lastrowid
            append(LOG/'cost.jsonl',dict(x,idx=k))
            print('cost-only',x['utc'],str(D(x['used'])-D(base['used'])),x['success_calls']-base['success_calls'],flush=True)
            if len(stable)>=3 and all(len({y[key] for y in stable[-3:]})==1 for key in ledger.COUNTS+('used',)):break
        with ledger.tx(db):
            db.execute("insert or replace into state values('closed','PROBE_CLOSED')")
        db.execute('PRAGMA wal_checkpoint(TRUNCATE)')
        db.execute('PRAGMA journal_mode=DELETE')
        db.close()
        put(ledger.CLOSED,dict(utc=utctime(),status='PROBE_CLOSED',valid=n,paid_additional_authorisation=False,ledger=fhash(ledger.DB),billing=fhash(LOG/'cost.jsonl'),selection=fhash(DATA/'selection.json')),locked=True)
        ledger.DB.chmod(0o400)
    check()
if __name__=='__main__':
    if sys.argv[1:]==['test']:check()
    elif sys.argv[1:]==['close']:close()
    else:raise SystemExit('close | test')
