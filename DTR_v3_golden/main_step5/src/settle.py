"""After the last authorized response, cost-only reconciliation and physical closure."""
from common import *
import fcntl,contextlib,socket
from unittest.mock import patch
import urllib.request as ur
import ledger,engine,ledger_checked,engine_checked,engine_steady,engine_both,engine_receipts,ledger_receipts,engine_cooldown
def settle():
    require(ledger.STOP.exists() and (EV/'inference_complete.json').exists(),'engine still active')
    marker=EV/'settled.json'
    if marker.exists():
        require(read(marker)['ledger']==fhash(ledger.DB) and read(marker)['meters']==fhash(LOG/'cost.jsonl'),'settlement changed')
        return
    with (LOG/'dispatch.lock').open('a') as fd:
        fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
        db=ledger.connect();s=selection();n=2560+120*(len(s['selected'])+len(s['repeated']))
        require(n==read(EV/'inference_complete.json')['valid']==db.execute('select n from totals').fetchone()[0],'seat mismatch')
        require(not db.execute("select 1 from seats where status not in ('failed','ok')").fetchone(),'inflight')
        base=json.loads(db.execute('select body from meters order by id limit 1').fetchone()[0])
        readings=[]
        for pause in (0,22,36,45,75,90,120):
            if pause:time.sleep(pause)
            x=ledger.meter('final.'+str(len(readings)+1))
            with ledger.tx(db):
                k=db.execute('insert into meters(utc,label,used,body) values(?,?,?,?)',(x['utc'],x['label'],x['used'],canonical(x))).lastrowid
            append(LOG/'cost.jsonl',dict(x,idx=k));readings.append(x)
            signal('read-only cost',D(x['used'])-D(base['used']),'provider successes',x['success_calls']-base['success_calls'])
            if len(readings)>=4 and all(len({v[key] for v in readings[-3:]})==1 for key in ledger.COUNTS+('used',)):break
        with ledger.tx(db):db.execute("insert or replace into state values('closed','DISPATCH_STOPPED')")
        db.execute('PRAGMA wal_checkpoint(TRUNCATE)');db.execute('PRAGMA journal_mode=DELETE');db.close()
        ledger.DB.chmod(0o400)
        put(marker,dict(utc=utctime(),valid=n,ledger=fhash(ledger.DB),meters=fhash(LOG/'cost.jsonl'),cost_reads=len(readings),stage3=False),locked=True)
def test():
    import ast,importlib,subprocess
    # The separately authorized single-seat diagnostic is exhausted. Do not import or run it.
    only=ROOT/'src/single_missing.py'
    require(fhash(only)==read(EV/'one_seat_policy.json')['source'],'single-seat source changed')
    mod=ast.parse(only.read_text())
    fn=next(x for x in mod.body if isinstance(x,ast.FunctionDef) and x.name=='run')
    cls=next(x for x in mod.body if isinstance(x,ast.ClassDef) and x.name=='One')
    require([ast.unparse(x) for x in fn.body[:2]]==['ledger.boundary()', 'engine.validate()'],'first guard changed')
    require([ast.unparse(x) for x in cls.bases]==['engine.Guard'] and not any(isinstance(x,ast.FunctionDef) and x.name=='__enter__' for x in cls.body),'inheritance changed')
    require(any(isinstance(x,ast.Import) and {(a.name,a.asname) for a in x.names}>={('ledger_receipts','ledger'),('engine_cooldown','engine')} for x in mod.body),'guard bindings changed')
    shared=dict(single_receipt='boundary_receipts',single_guard='guard_cooldown')
    require(ledger.CLOSED.is_file() and ledger.STOP.is_file(),'not closed')
    with contextlib.ExitStack() as s:
        hooks=[s.enter_context(patch.object(o,k,side_effect=AssertionError('network attempted'))) for o,k in (
           (socket,'getaddrinfo'),(socket.socket,'connect'),(socket.socket,'connect_ex'),(ur,'build_opener'),(ur,'urlopen'),(ledger.bill,'credential'))]
        db=dbopen()
        require(db.execute("select v from state where k='closed'").fetchone()[0]=='DISPATCH_STOPPED','database guard missing')
        denied=[]
        for name,fn in [('main',engine.launch),('manifest',engine.validate),('ledger',ledger.Guard().__enter__),('boundary',ledger.boundary),
                   ('main_checked',engine_checked.launch),('manifest_checked',engine_checked.validate),
                   ('ledger_checked',ledger_checked.Guard().__enter__),('boundary_checked',ledger_checked.boundary),('main_steady',engine_steady.launch),('manifest_steady',engine_steady.validate),('main_both',engine_both.launch),('manifest_both',engine_both.validate),('main_receipts',engine_receipts.launch),('manifest_receipts',engine_receipts.validate),('ledger_receipts',ledger_receipts.Guard().__enter__),('boundary_receipts',ledger_receipts.boundary),('main_cooldown',engine_cooldown.launch),('manifest_cooldown',engine_cooldown.validate),('guard_cooldown',engine_cooldown.Guard().__enter__)]:
            try:fn()
            except (ledger.BudgetStop,ledger_checked.BudgetStop,ledger_receipts.BudgetStop) as e:require(str(e)=='MAIN_STEP5_CLOSED','incorrect reason');denied.append(name)
            else:raise AssertionError('open route')
        require(set(shared.values())<=set(denied),'untested inherited guards')
        hooks.append(s.enter_context(patch.object(subprocess,'Popen',side_effect=AssertionError('child process attempted'))))
        for module in ('continue_batch','resume_checked','resume_steady','resume_both','resume_receipts','resume_cooldown'):
            try:importlib.import_module(module).main()
            except ValueError as e:require(str(e)=='closed','launcher reason');denied.append(module)
            else:raise AssertionError('launcher not closed')
        attempts=0
        for x in db.execute('select request from seats'):
            payload=json.loads(x[0])
            for fn in (ledger.dispatch,ledger_checked.dispatch,ledger_receipts.dispatch):
                try:fn(None,None,payload)
                except (ledger.BudgetStop,ledger_checked.BudgetStop,ledger_receipts.BudgetStop) as e:require(str(e)=='MAIN_STEP5_CLOSED','unexpected reason')
                else:raise AssertionError('sent')
            attempts+=1
        db.close();require(not any(t.called for t in hooks),'network or key')
    put(ANA/'NetworkDenial.json',dict(blocked=denied,static_inherited=shared,single_missing_executed=False,single_source=fhash(only),attempts=attempts,attempted_routes=3*attempts,network_calls=0,credential_access=0,closed=fhash(ledger.CLOSED)),locked=True)
    signal('network tripwire PASS',attempts+len(denied))
def close():
    if not ledger.CLOSED.exists():
        files=[ANA/name for name in ('InputIsolation.json','BillingAudit.json','MainStep5Audit.json','DualStatistics.json')]
        require(all(read(f)['status']=='PASS' for f in files),'incomplete audits')
        settle()
        put(ledger.CLOSED,dict(utc=utctime(),status='MAIN_STEP5_CLOSED',stage3_authorized=False,settlement=read(EV/'settled.json'),
          plan=fhash(ledger.AUTH),selection=fhash(DATA/'selection.json'),checks={f.name:fhash(f) for f in files}),locked=True)
    test()
if __name__=='__main__':{'settle':settle,'close':close,'test':test}[sys.argv[1]]()
