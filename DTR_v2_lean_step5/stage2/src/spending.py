"""Stage 2. One flight at a time. All numerical cost records are local and key-free."""
from design import *
from decimal import Decimal as Z
import time,threading,fcntl,sys
from concurrent.futures import ThreadPoolExecutor
import desk
BASE=Z('109.5799');G15=Z('131.2467');RES=Z('22.22')
PENDING=Z('.023565');LIMIT=Z(270);MAX=Z(300)
BILLS=LOG/'billing.jsonl';LEDGER=LOG/'batches.jsonl';FAIL=LOG/'failures.jsonl';FLIGHT=LOG/'transmissions'
class BudgetStop(RuntimeError):pass
def lines(f):return rows(f) if f.exists() else []
def ceiling(p):
    require(p['model']=='step-5' and p['temperature']==0.2 and p['max_tokens']==4096 and p['reasoning_effort']=='low','settings')
    require(set(p)==set(('model','messages','temperature','max_tokens','reasoning_effort','seed')) and len(p['messages'])==2,'not a standard request')
    size=300+sum(len(x['content'].encode()) for x in p['messages'])
    require(size<=30000,'oversize input')
    return max(Z('.55'),(Z(20)*size+Z(60)*4096)/1000000)
def state(b,peak,base):
    delta={k:b[k]-base[k] for k in ('total_calls','success_calls','failed_calls','input_tokens','cache_read_tokens','output_tokens','total_tokens','reasoning_tokens')}
    require(min(delta.values())>=0 and delta['total_calls']==delta['success_calls']+delta['failed_calls'],'counter rollback')
    require(b['currency']=='CNY' and peak>=G15,'account unexpected')
    f,c,o=[delta[k] for k in ('input_tokens','cache_read_tokens','output_tokens')]
    estimate=(Z('7.026377')*f+Z('.724626')*c+Z('18.896265')*o)/1000000
    cash=peak-BASE
    opening=max(RES,Z(base['used'])-BASE)
    # Always carry a floor for the previous unposted request. The whole historic measured peak also counts.
    accrued=max(estimate+opening,cash)
    adjusted=Z(base['used'])-BASE+estimate+max(Z(0),PENDING-(Z(base['used'])-G15))
    gap=max(Z(0),adjusted-cash)
    # Cover unposted usage and at least the empirical delayed-meter uncertainty.
    exposure=max(accrued,cash+gap*Z('1.3')+Z('.08'))
    require(cash<=MAX,'hard project limit')
    return dict(high=cash,opening=opening,estimate=estimate,accrued=accrued,unposted=gap,exposure=exposure,dc=delta)
def ok(st,payloads,first=False):
    add=sum(map(ceiling,payloads),Z(0))
    if st['exposure']+add>=LIMIT or st['high']>=LIMIT:raise BudgetStop('270 reserve')
    if first and st['exposure']+max(Z('1.25'),add)>=LIMIT:raise BudgetStop('arm reserve')
    if st['high']+add>=MAX:raise BudgetStop('hard ceiling')
    return add
def token_sum(rec):
    u=rec['usage'];c=u.get('cached_tokens',0)
    return [u['prompt_tokens']-c,c,u['completion_tokens'],u.get('reasoning_tokens',0),u['total_tokens']]
def counter_vals(dc):return [dc[k]for k in ('input_tokens','cache_read_tokens','output_tokens','reasoning_tokens','total_tokens')]
def stampfile(qid,a,t,i):return STEP/qid/a/f'{t}.{i}.json'
permits={};mutex=threading.Lock()
def take(permit,payload):
    desk.boundary()
    with mutex:
        require(permit is not None and permits.pop(permit,None)==sha(payload),'not a reserved request')
def armored(p):
    desk.boundary();k=object()
    with mutex:permits[k]=sha(p)
    return k
def historic():
    for name,expected in [('GATE1_CLOSED','801b3ad7dbb52848ad1c5260fcb32f27ec2496062640ed4727ae218b9b1dd069'),('GATE1_5_CLOSED','08874298a9809b965c26d79f6ef103c76c0e5928ec4b4bf2c29829b66a729901')]:
        require(fhash(PRIOR/name)==expected and read(PRIOR/name)['closed'],'previous gate drift')
def status(info,n,phase='执行',end=False):
    prefix=sorted((LOG/'prefix_drafts').glob('*.json'))
    npre=len(prefix)
    if not hasattr(status,'outcome'):status.outcome={}
    for p in prefix:
        if p.stem not in status.outcome:status.outcome[p.stem]=int(not any(e['verified'] for e in read(p)['events']))
    stalled=sum(status.outcome.values())
    done=[p for p in (LOG/'runs').glob('*/*.json') if p.stem!='prefix']
    cnt=Counter((p.parent.name,p.stem.startswith('r')) for p in done)
    nmain=sum(j==8 for (_,rep),j in cnt.items() if not rep)
    nrep=sum(j==8 for (_,rep),j in cnt.items() if rep)
    nc=info['dc']['success_calls'];failed=info['dc']['failed_calls']
    txt=f"""# Stage 2 · 方案 B+ · {phase}

更新时间 {utctime()}。仅限 Stage 2。Gate 1 与 Gate 1.5 原件保持封存。中期不发布各剂量结果。

| 项目 | 累计数 |
|---|---|
| 已完成前缀 / 入组 | {npre} / {stalled}（总入组目标 36，前缀上限 108） |
| 主块 / 重复块 | {nmain}/36，{nrep}/12 |
| 完整后缀臂 | {len(done)}/384 |
| 已对账批次 | {n} |
| 有效回复 / 失败发送 | {nc} / {failed} |
| 本阶段总 tokens | {info['dc']['total_tokens']:,} |
| 本阶段用量估值 | {info['estimate']:.4f} 元 |
| 全项目账面高水位 | {info['high']:.4f} 元 |
| 全项目含待结保护估计 | {info['exposure']:.4f} 元，270 元停发，300 元硬限 |

[锁定计划](data/plan.json) · [账单](logs/billing.jsonl) · [复核目录](checks/)
"""
    t=ROOT/'progress.new';t.write_text(txt);t.replace(ROOT/'PROGRESS.md')
def readout():
    b=rows(BILLS)
    return state(b[-1],max(Z(x['used'])for x in b),b[0])
def snapshot(label): # read-only cost endpoint, no inference
    historical=lines(BILLS)
    z=desk.cost(label)
    return z,state(z,max([Z(a['used'])for a in historical]+[Z(z['used'])]),historical[0] if historical else z)
class Guard:
    def __init__(self,phase):self.phase=phase
    def __enter__(self):
        desk.boundary()
        historic()
        self.lock=(LOG/'dispatch.lock').open('a')
        fcntl.flock(self.lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        self.plan=pinned()
        require(read(AUTH)['sha']==sha(self.plan) and self.phase in ('prefix','suffix'),'not approved')
        require(read(AUTH)['preflight']==fhash(D/'preflight.json') and read(D/'preflight.json')['ok'],'preflight incomplete')
        self.qs=qmap();self.current=None
        self.ledger=lines(LEDGER)
        files=set(f.stem for f in FLIGHT.glob('*.json'))
        require(files=={r['batch']for r in self.ledger},'unresolved transmission')
        self.nc=sum(r['success'] for r in self.ledger);self.failed=len(lines(FAIL))
        self.tot=[0]*5
        stubs=list(STEP.glob('*/*/*.json'))
        require(len(stubs)==self.nc,'reply count mismatch')
        for f in stubs:self.tot=[u+v for u,v in zip(self.tot,token_sum(read(f)))]
        self.known={x['batch']for x in self.ledger}
        bill=lines(BILLS)
        if not bill:bill=[desk.cost('Stage2_start')]
        self.b0=bill[0]
        require(self.b0['label']=='Stage2_start' and Z(self.b0['used'])>=G15,'billing opening')
        self.peak=max(Z(x['used']) for x in bill)
        self.check(self.phase+'_begin')
        return self
    def __exit__(self,*a):self.lock.close()
    def check(self,label):
        for j,delay in enumerate((0,2,4,8,15,30,60)):
            if delay:time.sleep(delay)
            r=desk.cost(label if not j else label+'.refresh'+str(j))
            self.peak=max(self.peak,Z(r['used']))
            st=state(r,self.peak,self.b0)
            if st['dc']['success_calls']==self.nc and st['dc']['failed_calls']==self.failed and counter_vals(st['dc'])==self.tot:break
        else:raise RuntimeError('unmatched account token or call counts')
        self.st=st
        return r
    def bind(self,q,arm):
        desk.boundary()
        require(q==derive_q(self.qs[q['id']],read(D/'assign'/(q['id']+'.json'))),'unauthorized candidate')
        if self.phase=='prefix':
            require(arm=='prefix' and not (D/'selected.json').exists(),'invalid phase')
        else:
            require((q['id'],arm) in queue(self.plan,read(D/'selected.json')),'invalid schedule')
            require(fhash(D/'split.json')==read(D/'replay_lock.json')['split_sha'],'unsealed snapshot')
        self.current=q,arm
    def batch(self,q,arm,r,requests):
        desk.boundary()
        require(self.current==(q,arm) and len(requests)==4 and r in (1,2,3),'unexpected dispatch')
        qid=q['id'];label=f'{qid}.{arm}.r{r}'
        from verifier import declaration
        for x in requests:
            ceiling(x)
            require(x['messages'][1]['content'].startswith('Target\n'+declaration(q)+'\n'),'target changed')
        dest=[stampfile(qid,arm,r,i+1) for i in range(4)]
        for i,p in enumerate(dest):
            if p.exists():require(read(p)['request_sha']==sha(requests[i]),'inconsistent replay')
        for trial in range(8):
            pending=[i for i,p in enumerate(dest) if not p.exists()]
            if not pending:break
            # Isolate the pilot carry at the first required completion. Only split the last real wave at close.
            if self.nc==0:pending=pending[:1]
            if self.phase=='suffix' and r==3 and (qid,arm)==queue(self.plan,read(D/'selected.json'))[-1]:
                if len(pending)==1 and pending==[3] and not trial==0:time.sleep(128)
                if len(pending)==4:pending=pending[:3]
            wave=label+'.s'+''.join(str(i+1)for i in pending)+'.try'+str(trial)
            if wave in self.known:continue
            require(self.nc+len(pending)<=5904,'project quota')
            before=self.check(wave+'.pre')
            reserve=ok(self.st,[requests[i] for i in pending],r==1 and trial==0)
            record={k:str(v)for k,v in self.st.items() if k!='dc'}
            req=FLIGHT/(wave+'.json')
            require(not req.exists(),'pending payment')
            when=utctime()
            put(req,dict(batch=wave,seats=[i+1 for i in pending],digests=[sha(requests[i]) for i in pending],
                 before=before,utc=when,inflight=str(reserve),limits=record),locked=True)
            from transport import send
            out={}
            with ThreadPoolExecutor(max_workers=4) as pool:
                fut={i:pool.submit(send,requests[i],armored(requests[i])) for i in pending}
                for i in pending:
                    v=fut[i].result();out[i]=v
                    z=dict(request_sha=sha(requests[i]),request=requests[i],batch=wave,seat=i+1,utc_start=when,**v)
                    if v['valid']:
                        put(dest[i],z,locked=True);self.nc+=1
                        self.tot=[u+w for u,w in zip(self.tot,token_sum(z))]
                    else:
                        append(FAIL,dict(batch=wave,seat=i+1,digest=sha(requests[i]),**v));self.failed+=1
            after=self.check(wave+'.post')
            row=dict(batch=wave,q=qid,arm=arm,r=r,seats=[i+1 for i in pending],before=before,after=after,
                     success=sum(int(o['valid']) for o in out.values()),paid=str(Z(after['used'])-Z(before['used'])))
            append(LEDGER,row);self.ledger.append(row);self.known.add(wave)
            status(self.st,len(self.ledger),self.phase)
            print('receipts',self.nc,'cash',str(self.st['high']),'est',round(self.st['estimate'],4),utctime(),flush=True)
            require(all(o['model']=='step-5' and o['usage']['completion_tokens']<=4096 for o in out.values() if o['valid']),'model drift')
            bad=[o for o in out.values() if not o['valid']]
            if bad:
                require(all(x['http'] in (429,500,502,503,504) for x in bad),'unexpected failure, needs review')
                time.sleep(min(8*2**trial,90))
        require(all(p.exists()for p in dest),'retry exhausted')
        return [read(p)for p in dest]
