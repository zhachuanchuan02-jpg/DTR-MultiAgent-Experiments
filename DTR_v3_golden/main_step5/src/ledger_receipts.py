"""One SQLite writer. Only a committed, uniquely reserved main seat may reach HTTPS."""
from base import *
from design import QS,SEATS,ARMS,OPTIONS,selection,branch
from protocol import template,hseed,declaration,count
import bill,sqlite3,fcntl,threading,contextlib,urllib.request,urllib.error
from concurrent.futures import ThreadPoolExecutor
CLOSED=ROOT/'MAIN_STEP5_CLOSED'
STOP=ROOT/'DISPATCH_STOPPED'
DB=LOG/'main.sqlite'
AUTH=DATA/'plan.json'
CHAT=bill.HOST+'/v1/chat/completions'
STOP_AT=D(2000); HARD=D(2200); BALANCE_FLOOR=D(2400)
K=('input_tokens','cache_read_tokens','output_tokens','reasoning_tokens','total_tokens')
COUNTS=K+('total_calls','success_calls','failed_calls')
class BudgetStop(RuntimeError):pass
def boundary():
    if CLOSED.exists() or STOP.exists():raise BudgetStop('MAIN_STEP5_CLOSED' if CLOSED.exists() else 'DISPATCH_STOPPED')
    require(AUTH.is_file(),'no precommit')
def ticks(x):return int((x*1000000).to_integral_value(rounding='ROUND_CEILING'))
def price(v):return (D('7.026377')*v[0]+D('.724626')*v[1]+D('18.896265')*v[2])/1000000
def tokens(u):
    cache=u.get('cached_tokens',u.get('prompt_cache_hit_tokens',u.get('cache_read_input_tokens',0)))
    a=[u['prompt_tokens']-cache,cache,u['completion_tokens'],u.get('reasoning_tokens',0),u['total_tokens']]
    require(min(a)>=0 and a[0]+a[1]+a[2]==a[4] and a[2]<=4096,'counter format')
    return a
def reserve(q,r,i,msg,repeat=False,arm=None,db=None):
    require(q==QS[q['id']] and i in SEATS and 1<=r<=5,'unknown seat')
    require(set(msg)=={'model','messages','max_tokens','reasoning_effort','temperature','seed'} and msg['model']=='step-5'
        and msg['temperature']==.2 and msg['max_tokens']==4096 and msg['reasoning_effort']=='low' and msg['seed']==hseed(q,r,i,repeat),'settings')
    a,b=msg['messages']
    require(a==dict(role='system',content=template(OPTIONS)) and b.keys()=={'role','content'} and b['role']=='user','shape')
    head='Target\n'+(q['opens']+'\n' if q['opens'] else '')+declaration(q)+f'\nSeat {i}, round {r} of 5. '
    require(b['content'].startswith(head),'payload statement')
    if b['content'].count('theorem DtrGoal ')!=1:
        import echo_guard
        echo_guard.check(q,arm,r,i,msg,db)
    size=300+sum(len(x['content'].encode()) for x in msg['messages'])
    require(size<=30000,'input too long')
    return max(D('.105'),(D(8)*size+D(20)*4096)/1000000*D('1.05')) if size>11000 else D('.105')
def token_fields(u):
    a={}
    for name in ['prompt_tokens','completion_tokens','total_tokens','prompt_cache_hit_tokens','prompt_cache_miss_tokens','reasoning_tokens','cache_read_input_tokens']:
        if type(u.get(name))==int:a[name]=u[name]
    for kind in ('prompt_tokens_details','completion_tokens_details'):
        for k in ('reasoning_tokens','cached_tokens','text_tokens'):
            v=(u.get(kind) or {}).get(k)
            if type(v)==int:a[k if k!='text_tokens' else kind+'_'+k]=v
    for k in ('cost','total_cost','amount'):
        if type(u.get(k)) in (float,int):a[k]=u[k]
    tokens(a)
    return a
def meter(label):
    for pause in (0,2,5,12,25,45):
        if pause:time.sleep(pause)
        try:
            x=bill.fetch()
            require(all(type(x[k])==int for k in COUNTS) and x['currency']=='CNY' and D(x['summary_total'])==5000,'meter fields')
            return dict(x,label=label)
        except Exception as ex:append(LOG/'meter_errors.jsonl',dict(utc=utctime(),kind=type(ex).__name__,status=getattr(ex,'code',0),label=label))
    raise BudgetStop('no reliable cost data')
DDL="""
CREATE TABLE IF NOT EXISTS meters(id INTEGER PRIMARY KEY, utc TEXT, label TEXT, used TEXT, body TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS waves(id INTEGER PRIMARY KEY,p TEXT NOT NULL,arm TEXT,r INT,try INT,meter_id INT,high_u INT,held_u INT,accrual_u INT,add_u INT,exposure_u INT,utc TEXT,after_meter INT,UNIQUE(p,arm,r,try));
CREATE TABLE IF NOT EXISTS seats(id INTEGER PRIMARY KEY,wave INT NOT NULL,p TEXT,arm TEXT,r INT,i INT,attempt INT,request TEXT,reqsha TEXT,hold_u INT,status TEXT,begin TEXT,end TEXT,answer TEXT,response_sha TEXT,UNIQUE(p,arm,r,i,attempt),FOREIGN KEY(wave) REFERENCES waves(id));
CREATE UNIQUE INDEX IF NOT EXISTS one_success ON seats(p,arm,r,i) WHERE status='ok';
CREATE INDEX IF NOT EXISTS live ON seats(status,hold_u);
CREATE TABLE IF NOT EXISTS usage(id INTEGER PRIMARY KEY REFERENCES seats(id),prompt INT,cached INT,completion INT,reasoning INT,total INT,visible_in INT,visible_out INT,seconds REAL,code INT);
CREATE TABLE IF NOT EXISTS totals(id INTEGER PRIMARY KEY CHECK(id=1),n INT,f INT,uncached INT,cached INT,completion INT,reasoning INT,total INT,rate_rejections INT);
INSERT OR IGNORE INTO totals VALUES(1,0,0,0,0,0,0,0,0);
CREATE TABLE IF NOT EXISTS state(k TEXT PRIMARY KEY,v TEXT);
"""
def connect():
    con=sqlite3.connect(DB,timeout=60,check_same_thread=False,isolation_level=None)
    con.row_factory=sqlite3.Row
    con.executescript('PRAGMA busy_timeout=60000;PRAGMA foreign_keys=ON;PRAGMA journal_mode=WAL;PRAGMA synchronous=FULL;'+DDL)
    return con
@contextlib.contextmanager
def tx(con):
    con.execute('BEGIN IMMEDIATE')
    try:
        yield
        con.commit()
    except BaseException:
        con.rollback();raise
def dispatch(g,ticket,payload):
    boundary()
    # A ticket exists once, for exactly one byte string, at one SQLite row.
    sid=g.claim(ticket,payload);when=utctime();t=time.monotonic()
    try:
        k=bill.credential()
        raw=canonical(payload).encode()
        require(k.encode() not in raw,'sensitive request')
        req=urllib.request.Request(CHAT,data=raw,headers={'Authorization':'Bearer '+k,'Content-Type':'application/json','Accept':'application/json','User-Agent':'DTR-v3-probe/1.0'})
        boundary()
        with urllib.request.build_opener(bill.FixedURL).open(req,timeout=300) as response:
            s=response.read().decode()
        require(k not in s,'sensitive reply')
        obj=json.loads(s);ch=obj['choices'][0];m=ch['message']
        model=obj.get('model','')
        require(re.fullmatch(r'[a-zA-Z0-9./_-]{1,75}',model),'model id')
        out=m.get('content') or '';finish=ch.get('finish_reason') or ''
        require(isinstance(out,str) and k not in out and not re.search(r'(?i)(?:sk-[A-Za-z0-9_-]{16,}|Bearer\s+\S{12,}|STEP_THESIS_API_KEY)',out),'sensitive text')
        require(re.fullmatch(r'[\w.-]{0,45}',finish),'finish')
        rec=dict(valid=True,http=200,content=out,model=model,finish=finish,usage=token_fields(obj['usage']))
    except Exception as exc:
        code=getattr(exc,'code',0)
        rec=dict(valid=False,http=code if type(code)==int else 0,failure=type(exc).__name__)
    rec.update(utc_start=when,utc_end=utctime(),latency_s=round(time.monotonic()-t,5),request_sha=sha(payload))
    rec.update(local_input=sum(count(m['content']) for m in payload['messages']),local_output=count(rec.get('content','')))
    g.finish(sid,rec)
    return rec
class Guard:
    def __init__(self):
        self.lock=threading.RLock();self.changed=threading.Condition(self.lock);self.permits={}
        self.cancel=threading.Event();self.nets=ThreadPoolExecutor(max_workers=12)
        self.sched=None;self.phase='prefix'
        self.sendlock=threading.Lock();self.burst=0;self.cool_until=0.;self.cool_count=0;self.in_barrier=set()
        self.next_send=0.;self.spread=1.6;self.last_good=0.
        self.status_lock=threading.Lock();self.completed={'prefix':set(),'main':set(),'repeat':set()}
    def __enter__(self):
        boundary()
        self.exclusive=(LOG/'dispatch.lock').open('a')
        fcntl.flock(self.exclusive,fcntl.LOCK_EX|fcntl.LOCK_NB)
        self.db=connect()
        require(not self.db.execute("SELECT 1 FROM state WHERE k='closed'").fetchone(),'ledger closed')
        require(not self.db.execute("SELECT 1 FROM seats WHERE status IN ('inflight','unknown','reserved')").fetchone(),'unresolved delivery')
        rec=self.db.execute('SELECT body FROM meters ORDER BY id LIMIT 1').fetchone()
        if not rec:
            one=meter('baseline.confirm')
            self.start=meter('baseline')
            require(all(self.start[x]==one[x] for x in COUNTS+('used',)),'unstable opening')
            put(EV/'baseline_check.json',one)
            self.record(self.start)
        else:self.start=json.loads(rec[0])
        self.peak=max(D(r[0]) for r in self.db.execute('SELECT used FROM meters'))
        require(D(self.start['summary_total'])-D(self.start['used'])>=HARD+BALANCE_FLOOR,'insufficient opening balance')
        self.no_choice=int(self.db.execute("select v from state where k='empty_total'").fetchone()[0])
        failures=self.db.execute("select count(*) from seats where status='failed' and json_extract(answer,'$.failure')='IndexError'").fetchone()[0]
        evidence=set()
        for row in self.db.execute("select v from state where k like 'no_choice.%'"):
            e=json.loads(row[0]);path=EV/('empty_'+str(e['ids'][0])+'.json')
            require(fhash(path)==e['evidence'] and read(path)['ids']==e['ids'],'no-choice evidence')
            evidence.update(e['ids'])
        require(len(evidence)==failures==self.no_choice,'no-choice count')
        self.match('open')
        return self
    def __exit__(self,*_):
        self.nets.shutdown();self.db.close();self.exclusive.close()
    def record(self,x):
        with tx(self.db):
            k=self.db.execute('INSERT INTO meters(utc,label,used,body) VALUES(?,?,?,?)',(x['utc'],x['label'],x['used'],canonical(x))).lastrowid
        append(LOG/'cost.jsonl',dict(x,idx=k))
        return k
    def local(self):
        x=self.db.execute('SELECT * FROM totals WHERE id=1').fetchone()
        live=self.db.execute("SELECT coalesce(sum(hold_u),0) FROM seats WHERE status in ('reserved','inflight','unknown')").fetchone()[0]
        return x['n'],x['f'],list(x)[3:8],live
    def read_meter(self,label):
        x=meter(label);idx=self.record(x)
        self.peak=max(self.peak,D(x['used']));delta=self.peak-D(self.start['used'])
        dc={k:x[k]-self.start[k] for k in COUNTS}
        require(min(dc.values())>=0 and dc['total_calls']==dc['success_calls']+dc['failed_calls'],'non-monotone account')
        n,f,v,held=self.local()
        server=[dc[k] for k in K]
        estimate=max(price(v),price(server))
        unposted=max(D(0),estimate-delta)
        exposure=delta+unposted*D('1.30')+D('.10')
        require(delta<HARD and D(x['summary_total'])-self.peak>=BALANCE_FLOOR,'hard budget')
        outstanding=self.db.execute("SELECT count(*) FROM seats WHERE status IN ('reserved','inflight','unknown')").fetchone()[0]
        require(dc['success_calls']<=n+self.no_choice+outstanding and dc['total_calls']<=n+f+outstanding,'unattributed request')
        rejected=self.db.execute("select rate_rejections from totals where id=1").fetchone()[0]
        # Probe established that some gateway 429s are absent from provider counters.
        match=(dc['success_calls']==n+self.no_choice and 0<=f-self.no_choice-dc['failed_calls']<=rejected and server==v)
        return dict(idx=idx,high=delta,held=D(held)/1000000,accrual=exposure,ok=match,n=n,f=f,dc=dc,expected=v,posted=server,observed=x)
    def match(self,label):
        with self.lock:
            for pause in (0,2,5,10,20,40,80):
                if pause:time.sleep(pause)
                z=self.read_meter(label)
                if z['ok'] and not z['held']:return z
                diff=[x-y for x,y in zip(z['posted'],z['expected'])]
                print('account check',label,'success delta',z['dc']['success_calls']-z['n'],'failed delta',z['dc']['failed_calls']-z['f'],'usage delta',diff,flush=True)
        raise BudgetStop('unmatched account counters')
    def plan(self,s):
        with self.lock:
            require(s==selection() and s==read(DATA/'selection.json'),'schedule changed')
            require(self.db.execute("SELECT count(*) FROM seats WHERE status='ok' AND arm='prefix'").fetchone()[0]==2560,'prefix incomplete')
            self.sched=s;self.phase="main"
    def allowed(self,q,arm,r):
        boundary()
        require(not self.cancel.is_set(),'dispatch halted')
        require(q==QS[q['id']],'bad question')
        if arm=='prefix':
            require(r in (1,2) and self.sched is None and not (DATA/'selection.json').exists(),'prefix out of phase')
        else:
            require(self.sched and branch(arm) in ARMS and r in (3,4,5),'out of scope')
            repeat=arm.startswith('rep_')
            require(self.phase==('repeat' if repeat else 'main') and q['id'] in self.sched['repeated' if repeat else 'selected'] and arm in self.sched['allocation'][q['id']][self.phase],'unselected suffix')
            v=read(DATA/'frozen'/(q['id']+'.json'))
            require(v['sha']==sha(v['body'])==self.sched['origins'][q['id']] and not v['body']['solved'],'wrong fork')
    def claim(self,t,payload):
        with self.lock:
            boundary()
            sid,h=self.permits.pop(t)
            require(sha(payload)==h,'payload changed')
            with tx(self.db):
                require(self.db.execute("UPDATE seats SET status='inflight',begin=? WHERE id=? AND status='reserved' AND reqsha=?",(utctime(),sid,h)).rowcount==1,'second send')
            self.changed.notify_all()
            return sid
    def finish(self,sid,y):
        with self.changed:
            st='ok' if y['valid'] else 'failed' if y['http'] else 'unknown'
            with tx(self.db):
                require(self.db.execute("UPDATE seats SET status=?,end=?,answer=?,response_sha=? WHERE id=? AND status='inflight' AND reqsha=?",(st,y['utc_end'],canonical(y),sha(y),sid,y['request_sha'])).rowcount==1,'unexpected completion')
                self.add_usage(sid,y,st)
            if st=='unknown':self.cancel.set()
            self.changed.notify_all()
    def add_usage(self,sid,y,st):
        v=tokens(y['usage']) if st=='ok' else [0]*5
        pv=(v[0]+v[1],v[1],v[2],v[3],v[4]) if st=='ok' else (None,)*5
        self.db.execute('INSERT INTO usage VALUES(?,?,?,?,?,?,?,?,?,?)',(sid,*pv,y['local_input'],y['local_output'],y['latency_s'],y['http']))
        if st in ('ok','failed'):
            self.db.execute('UPDATE totals SET n=n+?,f=f+?,uncached=uncached+?,cached=cached+?,completion=completion+?,reasoning=reasoning+?,total=total+?,rate_rejections=rate_rejections+? WHERE id=1',(int(st=='ok'),int(st=='failed'),*v,int(st=='failed' and y['http']==429)))
    def allocate(self,q,arm,r,requests):
        p=q['id'];label=f'{p}.{arm}.{r}'
        with self.changed:
            self.allowed(q,arm,r)
            pending=set(SEATS);received={}
            for a in self.db.execute("SELECT * FROM seats WHERE p=? AND arm=? AND r=?",(p,arm,r)):
                require(a['reqsha']==sha(requests[a['i']-1]) and a['status'] in ('ok','failed'),'ambiguous seat')
                if a['status']=='ok':
                    pending.remove(a['i']);received[a['i']]=json.loads(a['answer'])
            if not pending:return 0,received,{}
            trial=self.db.execute('SELECT coalesce(max(try),0)+1 FROM waves WHERE p=? AND arm=? AND r=?',(p,arm,r)).fetchone()[0]
            require(trial<=10 and len(requests)==4,'retry ceiling')
            costs={i:reserve(q,r,i,requests[i-1],arm.startswith('rep_'),arm,self.db) for i in sorted(pending)};add=sum(costs.values())
            while True:
                self.allowed(q,arm,r)
                z=self.read_meter(label+'.before.'+str(trial))
                if not z['held'] and not z['ok']:z=self.match(label+'.settle')
                # Account high-water, token lag and every live reservation included.
                prospective=z['accrual']+z['held']+add
                if z['high']>=STOP_AT or z['accrual']>=STOP_AT:raise BudgetStop('cash cutoff')
                if prospective<STOP_AT and prospective<HARD and D(self.start['summary_total'])-D(self.start['used'])-prospective>=BALANCE_FLOOR:break
                if z['held']:
                    self.changed.wait_for(lambda: self.local()[3]<ticks(z['held']) or self.cancel.is_set(),timeout=315)
                    continue
                raise BudgetStop('reserve cutoff')
            tickets={}
            with tx(self.db):
                require(self.db.execute("SELECT count(*) FROM seats WHERE status IN ('inflight','reserved','unknown')").fetchone()[0]+len(costs)<=12,'more than three lanes')
                wid=self.db.execute('INSERT INTO waves(p,arm,r,try,meter_id,high_u,held_u,accrual_u,add_u,exposure_u,utc) VALUES(?,?,?,?,?,?,?,?,?,?,?)',
                     (p,arm,r,trial,z['idx'],ticks(z['high']),ticks(z['held']),ticks(z['accrual']),ticks(add),ticks(prospective),utctime())).lastrowid
                for i,amount in costs.items():
                    h=sha(requests[i-1])
                    sid=self.db.execute("INSERT INTO seats(wave,p,arm,r,i,attempt,request,reqsha,hold_u,status) VALUES(?,?,?,?,?,?,?,?,?,'reserved')",
                        (wid,p,arm,r,i,trial,canonical(requests[i-1]),h,ticks(amount))).lastrowid
                    t=secrets.token_hex(24);self.permits[t]=(sid,h);tickets[i]=t
            return wid,received,tickets
    def limit(self):
        if self.cool_until and self.cool_until<=time.monotonic() and self.cool_count>=6:
            self.cool_until=0.;self.burst=0;self.cool_count=0
            append(LOG/'throttle.jsonl',dict(utc=utctime(),limit=3,reason='restored after quiet interval'))
        return 2 if self.cool_until else 3
    def observe(self,codes,wid):
        n=codes.count(429)
        if n:
            self.burst+=n;self.cool_count=0
            if self.burst>=2 or self.cool_until:
                self.cool_until=time.monotonic()+100
                append(LOG/'throttle.jsonl',dict(utc=utctime(),limit=2,wave=wid,reason='consecutive 429',seconds=100))
        else:
            self.burst=0
            if not codes:self.cool_count+=1
        self.changed.notify_all()
    def batch(self,q,arm,r,requests):
        p=q['id']
        with self.changed:
            while len(self.in_barrier)>=self.limit() and not self.cancel.is_set():self.changed.wait(timeout=120)
            self.allowed(q,arm,r)
            require(p not in self.in_barrier,'overlap within question')
            self.in_barrier.add(p)
        try:return self.roundtrip(q,arm,r,requests)
        finally:
            with self.changed:
                self.in_barrier.remove(p);self.changed.notify_all()
    def issue(self,q,arm,r,requests):
        with self.sendlock:
            # Clock actual seat starts. Never hold the database mutex through chat I/O.
            delay=self.next_send-time.monotonic()
            if delay>0:time.sleep(delay)
            wid,done,issued=self.allocate(q,arm,r,requests)
            if not issued:return wid,done,{}
            fs={i:self.nets.submit(dispatch,self,t,requests[i-1]) for i,t in issued.items()}
            with self.changed:
                self.changed.wait_for(lambda: not any(t in self.permits for t in issued.values()),timeout=30)
            self.next_send=time.monotonic()+self.spread
            return wid,done,fs
    def roundtrip(self,q,arm,r,requests):
        for retry in range(7):
            if retry:time.sleep(min(100,5*2**(retry-1))+int(sha([q['id'],arm,r,retry])[:2],16)/128)
            wid,done,futures=self.issue(q,arm,r,requests)
            if not futures:return [done[i] for i in SEATS]
            results={i:f.result() for i,f in futures.items()}
            with self.lock:
                z=self.read_meter('wave.'+str(wid)+'.after')
                with tx(self.db):self.db.execute('UPDATE waves SET after_meter=? WHERE id=?',(z['idx'],wid))
                codes=[v['http'] for v in results.values() if not v['valid']]
                self.observe(codes,wid)
                print(utctime(),'wave',wid,q['id'],arm,'r',r,'ok',z['n'],'err',codes,'cash',str(z['high']),'held',str(z['held']),flush=True)
                if z['high']>=STOP_AT:self.cancel.set()
            if codes:
                if any(c not in (429,500,502,503,504,529) for c in codes):raise BudgetStop('delivery check needed')
                continue
            done.update(results)
            return [done[i] for i in SEATS]
        raise BudgetStop('retry exhausted')
