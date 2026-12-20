"""Replay the archived pending wave on disposable copies, even after later progress."""
import sys,os
sys.dont_write_bytecode=True
def offline(event,args):
    if event.startswith('socket.') or event=='subprocess.Popen':raise AssertionError('no networking or subprocess')
    if event=='open' and isinstance(args[0],str):
        if args[0].endswith(('.zshrc','.env','auth.json')):raise AssertionError('credentials forbidden')
        if 'live' in args[0].split('/'):raise AssertionError('live access forbidden')
        if args[2] & (os.O_WRONLY|os.O_RDWR|os.O_TRUNC|os.O_CREAT) and '/offline/h030/checkpoint/' in args[0]:raise AssertionError('protected write')
sys.addaudithook(offline)
from common import *
from ledger import Writer,exclusive,recorded,sqlitefile,check_live,cashmap
import audit_money,transport,disconnect,contextlib,shutil,threading,http.client,urllib.error,sqlite3
from unittest.mock import patch
# The test adapter used by dry_run replaces Live.send when imported, so retain
# a reference to test the genuine exception handling against a fake fetch.
send=transport.Live.send
from dry_run import Sim,fixtures,fresh,request,denied
from collections import Counter
def check_io():
    obj=transport.Live.__new__(transport.Live);obj.meter_only=False;req=request(fixtures()['T001'])[0];checks=0
    for exc in [http.client.RemoteDisconnected(),http.client.IncompleteRead(b''),ConnectionResetError(),TimeoutError(),urllib.error.URLError('test'),
                *[urllib.error.HTTPError('offline',x,'test',{},None)for x in (403,400,429,503)]]:
        obj.stop=threading.Event()
        with patch.object(obj,'fetch',side_effect=exc):
            rec=send(obj,req,None,0)
        require(obj.stop.is_set()==(rec['http'] in (403,400)),'premature abort')
        require(transport.transient(rec)==(rec['http']==0),'classification')
        checks+=1
    obj.meter_only=True
    denied(lambda:send(obj,req,None,0))
    return checks
class Flaky(Sim):
    def __init__(self,mode):
        super().__init__(False);self.mode=mode;self.after=0
    def send(self,req,slot,offset):
        if slot[-1]!=1 or (self.calls[slot] and self.mode!='always'):return super().send(req,slot,offset)
        with self.lock:
            self.calls[slot]+=1
            err=dict(valid=False,http=0,failure='RemoteDisconnected')
            if self.mode=='partial':err['usage']={}
            if self.mode=='other':err['failure']='JSONDecodeError'
            if self.mode=='counted':self.m['failed_calls']+=1;self.m['total_calls']+=1
            return transport.normalize(None,err,req,utctime(),.2)
    def meter(self):
        v=super().meter()
        if self.calls:
            self.after+=1
            if self.mode=='charged' or self.mode=='late' and self.after==2:
                v['success_calls']+=1;v['total_calls']+=1;v['total_tokens']+=1;v['input_tokens']+=1
        return v
def auto():
    q=fixtures();p='T001';req=request(q[p])
    for mode in ['zero','counted','charged','late','other','partial','always']:
        io=Flaky(mode)
        with tempfile_dir() as base,exclusive(base):
            w=Writer(base,io,q)
            try:
                w.start();fn=lambda:w.dispatch([(p,'prefix',1,req)])
                if mode in ('zero','counted'):
                    got=fn()
                    require(len(got[0])==4 and w.ok==4 and w.failed==1 and sorted(io.calls.values())==[1,1,1,2],'idempotent retry')
                    w.align('settle');data,m,b=recorded(w.db,base)
                    require(data[0]['status']=='failed' and b[0]['post'] and data[-1]['attempt']==2,'retry tracking')
                    check=audit_money.verify(data,m,b,cashmap(data,m))
                    require(check['disconnects']==1 and check['disconnect_waves']==1,'finance')
                else:
                    denied(fn);denied(lambda:check_live(base))
                    require(max(io.calls.values())==(7 if mode=='always' else 1),'unsafe reissue')
                    if mode!='always':
                        require(read(base/'DISPATCH_STOPPED')['reason']=='unknown delivery','latch')
                        require(w.db.execute("select status from seats where id=1").fetchone()[0]=='unknown','premature failure')
            finally:w.close()
@contextlib.contextmanager
def tempfile_dir():
    import tempfile
    # The production reconciliation guard permits simulated runs only below offline/.
    with tempfile.TemporaryDirectory(dir=ROOT/'offline',prefix='transient-') as t:yield Path(t)
def snapshot(src,dst):
    for part in ('answer','request','backup','data'):
        shutil.copytree(src/part,dst/part)
    for name in ('run.sqlite','baseline.json','DISPATCH_STOPPED'):shutil.copyfile(src/name,dst/name)
def hist(base):
    with contextlib.closing(sqlitefile(base/'run.sqlite')) as db:
        a=list(db.execute('select id,status from seats order by id'))
        return dict(a),sha(list(db.execute('select * from usage order by id'))),db.execute('select post from batches where id=22').fetchone()[0]
def replay(src):
    info=disconnect.inspect(src)
    require(info['ids']==[158] and info['n']==161 and info['success']==159 and info['batch']==22,'wrong checkpoint')
    qs=read(DATA/'questions.json');p='H021'
    original_digest=fhash(src/'run.sqlite')
    statuses,usage,post=hist(src)
    require(statuses[71]=='failed' and statuses[158]=='unknown' and not post,'history')
    def copyio():
        a=Sim(False)
        for k in transport.COUNTS:a.m[k]=info['base'][k]
        for k,d in zip(transport.K,info['counts']):a.m[k]+=d
        a.m['success_calls']+=159;a.m['failed_calls']+=1;a.m['total_calls']+=160
        def meter():
            return dict(a.m,utc=utctime(),currency='CNY',summary_total=info['base']['summary_total'],
                used=str(D(info['previous']['used'])+D('.1')+D('.01')*len(a.calls)))
        a.meter=meter
        return a
    with tempfile_dir() as base:
        snapshot(src,base)
        unchanged=fhash(base/'run.sqlite')
        for stop in ('budget stop','hard budget','HTTP 403','meter HTTP 403','receipt persistence failure'):
            put(base/'DISPATCH_STOPPED',dict(reason=stop))
            denied(lambda:disconnect.recover(base,copyio()))
        shutil.copyfile(src/'DISPATCH_STOPPED',base/'DISPATCH_STOPPED')
        for gate in ('INFERENCE_COMPLETE.json','STAGE3_ACCEPTANCE.json','STAGE3_ACCEPTANCE','RECONCILIATION_BLOCKED'):
            put(base/gate,{})
            denied(lambda:disconnect.recover(base,copyio()))
            (base/gate).unlink()
        meta=base/'backup/000022.json';z=read(meta);put(meta,dict(z,sha='0'*64))
        denied(lambda:disconnect.recover(base,copyio()));put(meta,z)
        for k in (*transport.K,'success_calls','failed_calls','total_calls'):
            for delta in (-1,1):
                # One newly counted gateway failure is legal only together with total_calls.
                a=copyio();a.m[k]+=delta
                denied(lambda:disconnect.recover(base,a))
                require(not a.calls and fhash(base/'run.sqlite')==unchanged and (base/'DISPATCH_STOPPED').exists(),'mismatch released')
        a=copyio()
        require(disconnect.recover(base,a)==[158] and not a.calls,'expected meter-only')
        settled,usage2,post=hist(base)
        require(usage==usage2 and settled=={**statuses,158:'failed'} and post==47,'recovery writes')
        denied(lambda:disconnect.recover(base,copyio()))
        with exclusive(base):
            w=Writer(base,a,qs);w.start()
            try:
                require(w.ok==159 and w.failed==2 and len(w.cache)==159,'history reconstructed')
                req=request(qs[p])
                got=w.dispatch([(p,'prefix',1,req)])
                require(len(got[0])==4 and a.calls==Counter({(p,'prefix',1,1):1}),'reissued a paid success')
                w.align('settle');rr,mm,bb=recorded(w.db,base)
                f=audit_money.verify(rr,mm,bb,cashmap(rr,mm))
                require(f['successes']==160 and f['disconnects']==1,'post-recovery audit')
                require(all(fhash(base/d/f'{i}.json')==fhash(src/d/f'{i}.json') for d in ('answer','request')for i in range(1,162)),'changed immutable history')
            finally:w.close()
    require(fhash(src/'run.sqlite')==original_digest and hist(src)==(statuses,usage,None),'test source changed')
    return dict(ledger=original_digest,backup=info['backup'],batch=22,baseline_relative=info['counts'],ok=159,unknown=158,
               counter_drift_refusals=16,protected_gates=9,simulated_reissues=1,repaid_successes=0,retained_receipts=161)
def original():
    archive=ROOT/'offline/h030/checkpoint'
    prior=ROOT/'offline/h030/before/sealed/disconnect_recovery.json'
    require(fhash(prior)=='3b317b19f3095be70b84fc7d21402e4af4f670b1ef587443d19d369a07ab6da0','original test evidence')
    evidence=read(prior)['simulated_checkpoint']
    pins={
        'baseline.json':'373cc0857e5aaed3ecd682c004718b7b2013ef790dc81c75e0b749d4c34d5def',
        'reconciliation/22/000022.sqlite':evidence['backup'],
        'reconciliation/22/000022.json':'ad4036a84eb887c2f460f2065a36c8aea26631e38c34d0cf41b12a31f5ad034b',
        'reconciliation/22/DISPATCH_STOPPED':'c54105717607caaf12e0ad2bcfeb9a317dc7f847aeb1ca43b9a3eb80a2381d13',
        'reconciliation/22/confirmed.json':'31e3a9e444aa82d082a83e0f66e581ce5acf8d64912a2b33c1972a91e440e6b2'}
    def source(name):
        p=archive/name
        require(p.resolve()==p and p.is_file(),'checkpoint entry not a regular file')
        if name in pins:require(fhash(p)==pins[name],'checkpoint changed')
        return p
    with tempfile_dir() as src:
        # The current run.sqlite and backup/000022.* are later states. Only the
        # archived pre-confirmation image represents the unresolved delivery.
        for part in ('request','answer','data','backup'):(src/part).mkdir()
        for part in ('request','answer'):
            for i in range(1,162):
                rel=f'{part}/{i}.json'
                shutil.copyfile(source(rel),src/rel)
        shutil.copyfile(source('baseline.json'),src/'baseline.json')
        for name in ('000022.sqlite','000022.json','DISPATCH_STOPPED'):
            dest=src/name if name=='DISPATCH_STOPPED' else src/'backup'/name
            shutil.copyfile(source('reconciliation/22/'+name),dest)
        shutil.copyfile(src/'backup/000022.sqlite',src/'run.sqlite')
        receipt=read(source('reconciliation/22/confirmed.json'))
        info=disconnect.inspect(src)
        require(info['db']==receipt['previous'] and receipt['seats']==info['ids']==[158]
                and info['pre']==45 and info['failed']==2 and info['n']==161
                and info['counts']==evidence['baseline_relative'],'old pending transaction mismatch')
        a,b=receipt['readings']
        require([a['seq'],b['seq']]==[46,47] and disconnect.same_pair(a,b),'archived confirmations')
        results=replay(src)
        # A SQLite backup has its own physical digest. Keep the prior report
        # intact and compare every semantic assertion plus the actual image hash.
        require(results['ledger']==evidence['backup'] and
                {k:v for k,v in results.items() if k!='ledger'}==
                {k:v for k,v in evidence.items() if k!='ledger'},'historical regression changed')
        for name in pins:source(name)
        for part in ('request','answer'):
            for i in range(1,162):
                rel=f'{part}/{i}.json'
                require(fhash(src/rel)==fhash(source(rel)),'archived receipt changed')
        return results

if __name__=='__main__':
    checks=check_io();auto();checkpoint=original()
    out=dict(status='PASS',http_calls=0,credentials=0,transport=checks,auto=7,simulated_checkpoint=checkpoint)
    out['source']='archived batch 22 backup replay'
    put(ROOT/'offline/disconnect_recovery.json',out)
    print(canonical(out))
