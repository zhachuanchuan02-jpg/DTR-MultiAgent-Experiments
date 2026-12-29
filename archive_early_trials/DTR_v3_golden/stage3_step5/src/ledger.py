"""Single-writer ledger. Every network attempt has a durable pre-send intent.
An absent receipt is never evidence that a paid operation failed."""
from common import *
from transport import K,COUNTS,RETRY,tokens,transient,rejected
import disconnect
from protocol import count,template,hseed
from verifier import declaration
from collections import Counter
from concurrent.futures import ThreadPoolExecutor,as_completed
import sqlite3,shutil,contextlib,fcntl
DDL="""
CREATE TABLE IF NOT EXISTS batches(id INTEGER PRIMARY KEY,pre INTEGER NOT NULL,post INTEGER,exposure TEXT,slots TEXT,lanes INTEGER);
CREATE TABLE IF NOT EXISTS seats(id INTEGER PRIMARY KEY,batch INT NOT NULL,p TEXT,arm TEXT,r INT,i INT,attempt INT,reqsha TEXT,status TEXT,response_sha TEXT,hold TEXT,units TEXT,
 UNIQUE(p,arm,r,i,attempt),FOREIGN KEY(batch) REFERENCES batches(id));
CREATE UNIQUE INDEX IF NOT EXISTS good ON seats(p,arm,r,i) WHERE status='ok';
CREATE TABLE IF NOT EXISTS meters(seq INTEGER PRIMARY KEY,body TEXT);
CREATE TABLE IF NOT EXISTS usage(id INTEGER PRIMARY KEY,uncached INT,cached INT,output INT,reasoning INT,total INT,cl100k_in INT,cl100k_out INT,seconds REAL,retries INT,http INT,FOREIGN KEY(id) REFERENCES seats(id));
"""
def weight(v):return v[0]*7026377+v[1]*724626+v[2]*18896265
def reserve(req):
    n=300+sum(len(x['content'].encode()) for x in req['messages'])
    require(n<=30000,'input bound')
    return max(D('.105'),D(8*n+20*4096)*D('1.05')/1000000)
def cashmap(rows,meters):
    shares={x['id']:weight(tokens(json.loads(x['answer'])['usage'])) for x in rows if x['status']=='ok'}
    amount=(max(D(m['used'])for m in meters)-D(meters[0]['used']))*10**10
    require(int(amount)==amount and amount>0,'no or imprecise cash settlement')
    den=sum(shares.values());pos=prev=0;out={}
    for i,k in shares.items():
        pos+=k
        next_unit=pos*int(amount)//den
        out[i]=next_unit-prev;prev=next_unit
    return out
def sqlitefile(path):
    return sqlite3.connect(path.as_uri()+'?mode=ro&immutable=1',uri=True)
def recorded(db,base):
    data=[]
    for item in db.execute('select * from seats order by id'):
        x=dict(item);sid=x['id']
        for kind,key in (('request','reqsha'),('answer','response_sha')):
            file=base/kind/f'{sid}.json'
            text=file.read_text().rstrip('\n')
            require(sha(text)==x[key] and canonical(json.loads(text))==text,'content hash mismatch')
            x[kind]=text
        data.append(x)
    measures=[json.loads(r[0]) for r in db.execute('select body from meters order by seq')]
    groups=[dict(dict(b),slots=json.loads(b['slots'])) for b in db.execute('select * from batches order by id')]
    return data,measures,groups
@contextlib.contextmanager
def exclusive(base):
    require(base.resolve()==base and ROOT in base.parents,'run path')
    base.mkdir(exist_ok=True,parents=True)
    with (base/'writer.lock').open('a') as f:
        fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
        yield
def receipt_path(base,sid):return base/'answer'/f'{sid}.json'
def restore(base):
    dbpath=base/'run.sqlite'
    if dbpath.exists():return
    require(not any((base/('run.sqlite'+x)).exists()for x in ('-wal','-shm')),'orphan WAL')
    choices=sorted((base/'backup').glob('*.sqlite'),reverse=True)
    if not choices:
        require(not any((base/d).exists() for d in ('request','answer','data','batches','baseline.json')),'missing ledger, no backup')
        return
    source=choices[0];proof=read(source.with_suffix('.json'))
    require(proof['sha']==fhash(source),'bad backup')
    # Only restore an intact latest batch. Never roll back through a send intent.
    require(len(list((base/'request').glob('*.json')))==proof['n'] and len(list((base/'answer').glob('*.json')))==proof['n'],'unbacked attempts')
    temp=base/'restore.tmp';shutil.copyfile(source,temp)
    require(fhash(temp)==proof['sha'],'restore failure');os.replace(temp,dbpath)
def check_live(base):
    for p in (ROOT,base):
        for name in ('INFERENCE_COMPLETE.json','DISPATCH_STOPPED','STAGE3_ACCEPTANCE.json','STAGE3_ACCEPTANCE','RECONCILIATION_BLOCKED'):
            require(not os.path.lexists(p/name),'dispatch blocked')
class Writer:
    def __init__(self,base,source,qs):
        check_live(base)
        self.base=base;self.io=source;self.qs=qs
        self.path=base/'run.sqlite'
        restore(base)
        self.db=db=sqlite3.connect(self.path,timeout=60);db.row_factory=sqlite3.Row
        db.executescript('PRAGMA journal_mode=WAL;PRAGMA synchronous=FULL;PRAGMA fullfsync=ON;PRAGMA foreign_keys=ON;'+DDL)
        self.level=3;self.cool=0.;self.streak=0;self.clean=0
        self.tot=[0]*5;self.ok=self.failed=self.reject=0;self.count=0
        self.measures=[json.loads(x[0])for x in db.execute('select body from meters order by seq')]
        self.cache={};self.attempts=Counter();self.nb=db.execute('select count(*) from batches').fetchone()[0]
    def start(self):
        require(self.db.execute('pragma integrity_check').fetchone()[0]=='ok','ledger integrity')
        for x in self.db.execute('select * from seats order by id').fetchall():
            require(fhashstr(self.base/'request'/f"{x['id']}.json")==x['reqsha'],'intent drift')
            require(x['id']==self.count+1,'id sequence');self.count+=1
            f=receipt_path(self.base,x['id'])
            if not f.is_file():self.halt('unknown delivery')
            self.finish(x['id'],read(f))
            if self.db.execute('select status from seats where id=?',(x['id'],)).fetchone()[0]=='unknown':self.halt('unknown delivery')
        require(len(list((self.base/'request').glob('*.json')))==self.count==len(list((self.base/'answer').glob('*.json'))),'orphan records')
        if not self.measures:
            require(not self.count and not (self.base/'baseline.json').exists(),'missing baseline')
            self.readmeter('baseline')
        put(self.base/'baseline.json',self.measures[0],locked=True)
        require(D(self.measures[0]['summary_total'])-D(self.measures[0]['used'])>=900,'insufficient opening balance')
        anchor=self.align('resume' if self.nb else 'confirm')
        if not self.nb:require(D(anchor['used'])==D(self.measures[0]['used']),'unstable baseline')
        for b in self.db.execute('select id from batches where post is null').fetchall():
            require(b['id']==self.nb,'open prior batch')
            with self.db:self.db.execute('update batches set post=? where id=?',(anchor['seq'],self.nb))
        if self.nb:
            self.backup()
            recent=self.db.execute('select http from usage order by id desc limit 12').fetchall()
            if any(x[0]==429 for x in recent):self.level=2;self.cool=time.monotonic()+100
        self.progress()
    def halt(self,reason):
        self.io.stop.set()
        if not (self.base/'DISPATCH_STOPPED').exists():put(self.base/'DISPATCH_STOPPED',dict(reason=reason,utc=utctime()),locked=True)
        raise RuntimeError(reason)
    def finish(self,sid,rec):
        x=self.db.execute('select * from seats where id=?',(sid,)).fetchone()
        require(x and rec['request_sha']==x['reqsha'],'unmatched delivery')
        key=(x['p'],x['arm'],x['r'],x['i']);http=rec['http']
        status='ok' if rec.get('valid') is True and http==200 else 'failed' if rejected(rec) else 'unknown'
        if transient(rec) and x['status']=='failed':
            post=self.db.execute('select post from batches where id=?',(x['batch'],)).fetchone()[0]
            require(post and 2<=post<=len(self.measures) and disconnect.same_pair(*self.measures[post-2:post]),'missing disconnect confirmation')
            status='failed'
        v=tokens(rec['usage']) if status=='ok' else [0]*5
        if x['status']=='issued':
            with self.db:
                self.db.execute('update seats set status=?,response_sha=? where id=?',(status,sha(rec),sid))
                self.db.execute('insert into usage values(?,?,?,?,?,?,?,?,?,?,?)',(sid,*v,rec['local_input'],rec['local_output'],rec['latency_s'],x['attempt']-1,http))
        else:require(x['status']==status and x['response_sha']==sha(rec),'conflicting duplicate')
        if status=='unknown':return
        if x['attempt']<=self.attempts[key]:return
        require(key not in self.cache and self.attempts[key]+1==x['attempt'],'non-idempotent issue')
        self.attempts[key]+=1
        if status=='ok':
            self.ok+=1;self.cache[key]=rec;self.tot=[a+b for a,b in zip(self.tot,v)]
        else:self.failed+=1;self.reject+=int(http in (0,429))
    def readmeter(self,label):
        check_live(self.base)
        try:m=self.io.meter()
        except Exception:
            if self.io.stop.is_set():self.halt('meter HTTP 403')
            raise
        require(all(type(m[k])==int and m[k]>=0 for k in COUNTS) and m['currency']=='CNY' and D(m['used']).is_finite() and D(m['summary_total'])>=D(m['used'])>=0,'meter format')
        m=dict(m,label=label,seq=len(self.measures)+1)
        with self.db:self.db.execute('insert into meters values(?,?)',(m['seq'],canonical(m)))
        self.measures.append(m);first=self.measures[0]
        dc={k:m[k]-first[k]for k in COUNTS}
        upper={**dict(zip(K,self.tot)), 'success_calls':self.ok,'failed_calls':self.failed,'total_calls':self.ok+self.failed}
        if m['summary_total']!=first['summary_total'] or any(dc[k]<0 or dc[k]>upper[k] for k in COUNTS) or dc['total_calls']!=dc['success_calls']+dc['failed_calls']:self.halt('unattributed metering')
        if self.high()>=900:self.halt('hard budget')
        return m
    def align(self,label):
        if label=='disconnect':
            # The pending receipt remains unknown until both exact reads succeed.
            self.backup()
            try:
                info=disconnect.expected(self.base,self.db)
                pair=disconnect.align(self.io,info,lambda:check_live(self.base))
            except Exception as exc:
                reason=str(exc)
                self.halt(reason if reason in ('hard budget','budget stop','meter HTTP 403') else 'unknown delivery')
            disconnect.commit(self.db,info,pair)
            self.measures.extend(pair)
            for sid in info['ids']:self.finish(sid,read(receipt_path(self.base,sid)))
            return pair[-1]
        for pause in (0,2,5,12,30,60):
            if self.io.live and pause:time.sleep(pause)
            m=self.readmeter(label);d={k:m[k]-self.measures[0][k] for k in COUNTS}
            if [d[k]for k in K]==self.tot and d['success_calls']==self.ok and 0<=self.failed-d['failed_calls']<=self.reject:return m
        self.halt('unreconciled usage')
    def high(self):return max(D(x['used']) for x in self.measures)-D(self.measures[0]['used'])
    def backup(self):
        dest=self.base/'backup';dest.mkdir(exist_ok=True)
        k=self.nb;out=dest/f'{k:06}.sqlite';tmp=dest/'next.tmp'
        if tmp.exists():tmp.unlink()
        with contextlib.closing(sqlite3.connect(tmp)) as b:
            self.db.backup(b)
            b.execute('pragma journal_mode=DELETE')
        with contextlib.closing(sqlitefile(tmp)) as b:
            require(b.execute('PRAGMA integrity_check').fetchone()[0]=='ok' and not b.execute('PRAGMA foreign_key_check').fetchall(),'bad backup')
            for table in ('batches','seats','meters','usage'):
                require(b.execute('select count(*) from '+table).fetchone()[0]==self.db.execute('select count(*) from '+table).fetchone()[0],'incomplete backup')
            require(b.execute("select count(*) from seats where status='issued'").fetchone()[0]==0,'open tickets')
        os.replace(tmp,out)
        digest=fhash(out)
        proof=dict(batch=k,n=self.count,sha=digest,meter=len(self.measures),checked=True)
        put(out.with_suffix('.json'),proof)
        require(read(out.with_suffix('.json'))==proof and fhash(out)==digest,'backup hash')
        # Keep three recent read-back images plus every 50th. All receipts and digests remain.
        if k>3 and (k-3)%50:
            old=dest/f'{k-3:06}.sqlite'
            if old.exists():old.unlink()
    def progress(self,done=False):
        status='推理已结束，等待离线验收' if done else '运行中，分档结果封存'
        prefix=len(list((self.base/'data/frozen').glob('*.json')))
        arms=len(list((self.base/'data/blocks').glob('*/*.json')))-len(list((self.base/'data/blocks').glob('*/prefix.json')))
        text=f'# Stage 3 · {status}\n\n{utctime()}\n\n前缀完成 {prefix}/{len(self.qs)} 题，后缀完成 {arms} 臂。有效 {self.ok} 席，拒绝 {self.failed} 次，累计 {self.tot[-1]:,} token。账面增量高水位 {self.high():.4f} 元。调度上限 {self.level} 路。\n'
        where=ROOT if self.io.live else self.base
        t=where/'PROGRESS.md.tmp';t.write_text(text);os.replace(t,where/'PROGRESS.md')
    def allowed(self,p,a,r,i,payload):
        q=self.qs[p];prefix=a=='prefix'
        require((prefix and r in (1,2)) or (a in ARMS and r in (3,4,5) and p in read(self.base/'data/selection.json')['eligible']),'eligibility')
        if not prefix:require(len(list((self.base/'data/frozen').glob('*.json')))==len(self.qs),'prefix gate')
        require(i in S and set(payload)=={'model','messages','temperature','seed','max_tokens','reasoning_effort'} and payload['temperature']==0.2 and payload['max_tokens']==4096 and payload['model']=='step-5' and payload['reasoning_effort']=='low' and payload['seed']==hseed(q,r,i),'request configuration')
        x,y=payload['messages']
        head='Target\n'+(q['opens']+'\n' if q['opens'] else '')+declaration(q)+f'\nSeat {i}, round {r} of 5. '
        require(x==dict(role='system',content=template(OPTIONS)) and y.keys()=={'role','content'} and y['role']=='user' and y['content'].startswith(head),'prompt shape')
    def dispatch(self,group):
        require(1<=len(group)<=3 and len(set(p for p,*_ in group))==len(group),'lane collision')
        while True:
            check_live(self.base)
            todo=[]
            for p,a,r,reqs in group:
                require(len(reqs)==4,'round not synchronous')
                for i,req in enumerate(reqs,1):
                    key=p,a,r,i
                    self.allowed(*key,req)
                    if key in self.cache:
                        require(self.cache[key]['request_sha']==sha(req),'successful seat drift')
                    else:todo.append((key,req))
            if not todo:return [[self.cache[p,a,r,i]for i in S]for p,a,r,_ in group]
            if self.level==2 and self.clean>=6 and time.monotonic()>=self.cool:self.level=3;self.streak=0
            lanes=list(dict.fromkeys(k[0]for k,v in todo))[:self.level]
            todo=[(k,v) for k,v in todo if k[0] in lanes]
            trial=max(self.attempts[key] for key,_ in todo)
            if trial>=7:self.halt('retry ceiling')
            if self.io.live and trial:time.sleep(min(100,5*2**(trial-1)))
            self.wave(todo,lanes)
    def wave(self,todo,lanes):
        pre=self.align('before')
        hold=[reserve(req)for key,req in todo]
        high=self.high();unposted=max(D(0),D(weight(self.tot))/10**12-high)
        exposure=high+unposted*D('1.30')+D('.10')+sum(hold)
        if exposure>=800 or exposure>=900 or exposure>D(pre['summary_total'])-D(self.measures[0]['used']):self.halt('budget stop')
        require(not self.db.execute("select 1 from seats where status not in ('ok','failed')").fetchone(),'unsettled tickets')
        require(len(todo)<=12 and self.ok+len(todo)<=len(self.qs)*80,'dispatch bound')
        ids=list(range(self.count+1,self.count+1+len(todo)));self.nb+=1
        with self.db:
            self.db.execute('insert into batches values(?,?,?,?,?,?)',(self.nb,pre['seq'],None,str(exposure),canonical(ids),self.level))
            for sid,((p,a,r,i),req),h in zip(ids,todo,hold):
                put(self.base/'request'/f'{sid}.json',req,locked=True)
                self.db.execute('insert into seats(id,batch,p,arm,r,i,attempt,reqsha,status,hold) values(?,?,?,?,?,?,?,?,?,?)',
                   (sid,self.nb,p,a,r,i,self.attempts[p,a,r,i]+1,sha(req),'issued',str(h)))
        self.count+=len(ids)
        def one(sid,key,req):
            result=self.io.send(req,key,lanes.index(key[0])*self.io.delay)
            try:put(receipt_path(self.base,sid),result,locked=True)
            except Exception:
                self.io.stop.set()
                raise
            return result
        results=[]
        with ThreadPoolExecutor(max_workers=12) as net:
            tasks={net.submit(one,sid,k,msg):sid for sid,(k,msg) in zip(ids,todo)}
            failed_write=False
            for fx in as_completed(tasks):
                try:
                    item=fx.result();self.finish(tasks[fx],item);results.append(item)
                except Exception:
                    self.io.stop.set();failed_write=True
            if failed_write:self.halt('receipt persistence failure')
        if self.io.stop.is_set() or any(not (x.get('valid') is True and x['http']==200 or rejected(x) or transient(x)) for x in results):
            self.backup();self.halt('HTTP 403' if any(x['http']==403 for x in results) else 'unknown delivery')
        if any(transient(x) for x in results):
            self.align('disconnect')
        else:
            post=self.align('after')
            with self.db:self.db.execute('update batches set post=? where id=?',(post['seq'],self.nb))
        n=sum(t['http']==429 for t in results)
        if n:
            self.streak+=n;self.clean=0
            if self.streak>=2 or self.level==2:self.level=2;self.cool=time.monotonic()+100
        else:
            self.streak=0
            if all(t['valid']for t in results):self.clean+=1
        self.backup();self.progress()
        if self.high()>=800:self.halt('budget stop')
    def close(self):
        self.db.close()
    def complete(self,n):
        require(self.ok==n and self.ok+self.failed==self.count,'coverage')
        last=self.align('close')
        if self.io.live:
            for dt in (22,36,45,75,90,120):
                time.sleep(dt);last=self.align('settlement')
        require(len({D(m['used'])for m in self.measures[-2:]})==1,'bill still moving')
        data,meters,batches=recorded(self.db,self.base)
        values=cashmap(data,meters)
        with self.db:self.db.executemany('update seats set units=? where id=?',[(str(val),idx)for idx,val in values.items()])
        self.backup();self.progress(True)
        self.db.execute('pragma wal_checkpoint(TRUNCATE)');self.db.execute('pragma journal_mode=DELETE')
        self.db.close()
        doc=dict(valid=n,attempts=self.count,batches=self.nb,high=str(self.high()),balance=str(D(last['summary_total'])-max(D(x['used']) for x in meters)),
           ledger=fhash(self.path),synthetic=not self.io.live,utc=utctime(),plan=fhash(DATA/'plan.json'),selection=fhash(self.base/'data/selection.json'))
        put(self.base/'INFERENCE_COMPLETE.json',doc,locked=True)
        put(self.base/'DISPATCH_STOPPED',dict(utc=utctime(),inference=sha(doc)),locked=True)
        return doc
def fhashstr(p):return sha(p.read_text().rstrip('\n'))
