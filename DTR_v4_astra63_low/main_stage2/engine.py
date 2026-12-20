"""Global admission, journal recovery and two-wave engine. No implicit spawning."""
from common import *
from collections import Counter,defaultdict
from events import Ledger,identity
from protocol import configure,SMOKE,smoke_ok
from quota import *
from plan import screen_history,lock_b,gap_table,suffix_keys
from lane import Lane,Fair

def lock_c(s,p,b,samples,ledger):
    manifest=b['body']
    todo=list(suffix_keys(p,manifest,2))
    complete={}
    for name in suffix_keys(p,manifest,1):
        keys=ledger.by_name.get(name)
        require(keys and keys[-1] in ledger.checks,'missing primary '+name)
        complete[name]=ledger.checks[keys[-1]]['sha']
    require(len(complete)==4320 and len(todo)==len(set(todo))==5760,'C denominator')
    require(samples and samples[-1]['reason']=='phase1-end','missing phase1 checkpoint')
    cutoff=samples[-1]['sample']['key']
    ordered=sorted(ledger.order,key=lambda k: (ledger.requests[k]['started'],k))
    final=ordered.index(cutoff)
    keys=ordered[:final+1]
    return sealed(dict(plan=plan_id(p),B=b['sha'],screened=manifest['screened'],prefixes=manifest['enrolled'],
        first36=complete,remaining=todo,todo_sha=sha(todo),window=samples[-1]['sample']['resets_at'],
        quota=budget_view(samples),sample_count=len(samples),history_sha=sha(samples),
        attempts=len(keys),attempt_digest=sha([[k,sha(ledger.receipts[k])] for k in keys])))

def point_forecast(mode,screened,committed,locked):
    # Before B the 103-question estimate is explicitly provisional.
    if mode=='wave2':
        return max(0,5760-(committed-(8*screened+4320)))
    total=8*(screened if locked else min(120,max(103,screened)))+(4320 if mode=='wave1' else 10080)
    return max(0,total-committed)

def load_records(s,glob):
    return [check_sha(s.get(k),k) for k in s.files(glob)]

def completion(s,mode):
    return 'state/'+('wave1' if mode=='wave1' else 'final')+'.complete.json'

class Engine:
    def __init__(self,s,plan,inputs,qs,mode,io,lean,prerun=False):
        self.prerun=prerun
        require(s.synthetic==io.virtual,'transport/store mismatch')
        self.s=s;self.plan=plan;self.plan_sha=plan_id(plan);self.qs=qs;self.mode=mode;self.io=io;self.now=io.now;self.lean=lean
        configure(inputs['shield'])
        self.ledger=Ledger(s,self.plan_sha)
        self.control=Control()
        self.samples=[];self.snaps={};self.b=None;self.c=None
        self.net={};self.pending={};self.blocked=None;self.signal=None;self.peak=0
        self.segment=0;self.last_start=0;self.credit=0;self.phase=1;self.committed=0
        self.counts=Counter();self.costs=defaultdict(Counter)
        self.periods=[];self.segments=[]
        self.minutes=Counter();self.stats_physical=Counter();self.batches_done=Counter()
        self.fair=None;self.current=None
        self.last_poll=0;self.probes=0;self.smokes=0
        self.partial_approval=False

    def interrupt(self,signum,*_):
        self.signal='signal '+str(signum)
        if not self.blocked:self.blocked=Block(self.signal)

    def fatal(self,e):
        if not self.blocked:self.blocked=e

    def check_open(self):
        if self.blocked:raise self.blocked
        empty()

    def restore(self,validate=True):
        s=self.s
        self.ledger.replay()
        self.samples=load_records(s,'quota/samples/*.json')
        self.snaps={Path(k).stem:s.get(k) for k in s.files('frozen/*.json')}
        for q,x in self.snaps.items():check_sha(x,q)
        if s.has('locks/B.json'):
            self.b=s.get('locks/B.json')
            require(self.b==lock_b(self.plan,self.snaps),'B mismatch')
        if s.has('locks/C.json'):
            self.c=s.get('locks/C.json')
            require(self.b and self.c==lock_c(s,self.plan,self.b,self.samples[:self.c['body']['sample_count']],self.ledger),'C mismatch')
        completed_rounds=s.files('rounds/*.json')
        self.committed=4*len(completed_rounds)
        for path in completed_rounds:
            q,kind,arm,r=Path(path).stem.split('-')
            self.batches_done[(q,kind)]+=1
            self.batches_done[kind+'/'+arm]+=4
        self.segments=load_records(s,'state/segments/*.json')
        self.segment=len(self.segments)
        for k in sorted(self.ledger.order,key=lambda a:self.ledger.receipts[a]['ended']):
            rc=self.ledger.receipts[k]
            kind=self.ledger.requests[k]['identity']['meta']['kind']
            self.account(k)
            self.last_start=max(self.last_start,timestamp(rc['network_started']))
            self.control.record(rc)
            if kind=='heartbeat':
                self.control.checkpoint()
                self.probes+=1
            if kind=='smoke':self.smokes+=1
        if validate and (self.ledger.order or self.segments or self.snaps or self.committed or self.b or self.c):
            from replay import pre_resume
            pre_resume(self)
            self.recover_completed_boundary()

    def recover_completed_boundary(self):
        # A process may have been interrupted after the final heartbeat but before an
        # immutable marker was installed. Recover only the exact, already paid boundary.
        if not self.samples or not self.b or not self.segments:return
        final=self.samples[-1]
        if final['stop'] or final['mode']!=self.mode or final['sample']['key']!=self.ledger.order[-1]:return
        if final['reason'] not in ('phase1-end','phase2-end'):return
        phase=1 if final['reason']=='phase1-end' else 2
        expected=8*len(self.snaps)+(4320 if phase==1 else 10080)
        require(expected==final['committed']==self.committed==self.counts['formal'],'uncommitted boundary')
        if phase==1 and not self.c:
            self.c=lock_c(self.s,self.plan,self.b,self.samples,self.ledger)
            self.s.put('locks/C.json',self.c)
        if phase==1 and self.mode=='all':return
        require(self.c and (phase==1)==(self.mode=='wave1'),'mode boundary mismatch')
        marker=completion(self.s,self.mode)
        if not self.s.has(marker):
            self.s.put(marker,sealed(dict(mode=self.mode,plan=self.plan_sha,B=self.b['sha'],C=self.c['sha'],
                formal=expected,attempts=len(self.ledger.order),sample_count=len(self.samples),
                time=final['sample']['utc'])))

    def prepare_mode(self):
        s=self.s
        route='continuous' if self.mode=='all' else 'split'
        if s.has('state/route.json'):
            require(s.get('state/route.json')==dict(route=route,plan=self.plan_sha),'route mixing',Amendment)
        else:
            require(not self.ledger.order and not self.segments and self.mode!='wave2','new route without valid start',Amendment)
        if self.mode=='wave2':
            require(self.c and s.has('state/wave1.complete.json'),'Wave 1 incomplete',Amendment)
            window=self.c['body']['window']
            if early_history(self.samples):
                require(not self.prerun and window==PREVIOUS_RESET and
                        self.samples[-1]['sample']['resets_at']==EARLY_NEW_RESET,'additional window not authorized',Budget)
            elif self.prerun:
                require(window==PREVIOUS_RESET and self.now()+790<window,'old window unavailable',Budget)
            else:
                require(self.now()>=window,'old weekly window still active',Budget)
            if not s.synthetic:
                from audit_stage2 import validate_wave1
                validate_wave1(s,self.plan_sha,self.c)
        if self.mode=='all' and not self.segments:
            require(self.now()>=PREVIOUS_RESET,'wait for fresh window',Budget)
        if self.mode=='wave1' and not self.segments:
            require(self.now()<PREVIOUS_RESET,'initial wave1 window expired',Budget)
        own=[x for x in self.samples if x['mode']==self.mode]
        if own:
            last=own[-1]
            reset=last['sample']['resets_at']
            if self.mode=='wave2' and self.now()>=reset:
                require(reset==PREVIOUS_RESET and not self.prerun,'additional window not authorized',Budget)
            if self.now()>=reset:
                self.partial_approval=validate_authorization(s,self.mode,reset,self.now(),self.plan_sha)
            else:
                require(last['stop'] not in ('net weekly limit','absolute weekly limit','1 pp safety reserve',
                        'unexpected window or time','same-window decrease','fresh full window required','new window not verified'),
                        'window remains stopped',Budget)
                require(not any(z['used_percent']>=100 and z['resets_at']>self.now() for z in last['sample']['short']),
                    'short window still exhausted',Budget)
                require(reset-self.now()>790,'too close to reset',Budget)
        self.phase=2 if self.c else 1

    def recover_verifications(self):
        """Drain already paid work before the startup heartbeat, without issuing seats."""
        groups={}
        for k in self.ledger.order:
            m=self.ledger.requests[k]['identity']['meta']
            if m['kind']=='seat' and self.ledger.receipts[k]['ok'] and k not in self.ledger.checks:
                groups.setdefault((m['question'],m['block'],m['arm'],m['round'],m['slot']),set()).add(k)
        for (q,b,a,r,slot),keys in groups.items():
            self.check_open()
            lane=Lane(self,q,b,a,self.plan['slots'][slot-1] if slot is not None else None)
            require(lane.r==r and self.s.has('state/barriers/'+lane.group()+'.json'),'missing recovery barrier')
            lane.stage()
            self.drain()
            self.check_open()
            require(keys<=self.ledger.checks.keys(),'incomplete verification recovery')

    def start_segment(self):
        if not self.s.synthetic and 'expansion' in self.plan:
            from expand_stage2 import require_clearance
            require_clearance(self.s)
        self.prepare_mode()
        self.check_open()
        info=self.io.version()
        from prepare import runtime_matches
        if self.segments:
            base=self.segments[0]['runtime']
            require(all(runtime_matches(self.plan,j,base,z['runtime'])
                        for j,z in enumerate(self.segments,1)) and
                    runtime_matches(self.plan,self.segment+1,base,info),'runtime drift requires review',Amendment)
        self.recover_verifications()
        self.check_open()
        self.s.put('state/route.json',dict(route='continuous' if self.mode=='all' else 'split',plan=self.plan_sha))
        self.segment+=1
        obj=dict(seq=self.segment,mode=self.mode,at=iso(self.now()),plan=self.plan_sha,runtime=info,prior=sha(self.segments[-1]) if self.segments else None)
        if self.mode=='wave2':obj['prerun']=self.prerun
        self.s.put(f'state/segments/{self.segment:05}.json',sealed(obj))
        self.segments.append(obj)
        self.checkpoint('startup')
        self.check_open()
        self.smokes+=1
        rc=self.aux('smoke',self.smokes,SMOKE)
        t=self.now()
        result=self.lean.submit(smoke_ok,rc['text']).result()
        self.ledger.mark(rc['key'],result,t,self.now(),0)
        self.check_open()

    def account(self,k):
        rc=self.ledger.receipts[k]; req=self.ledger.requests[k]
        meta=req['identity']['meta']
        kind=meta['kind']
        bucket=(meta.get('block') if kind=='seat' and rc['ok'] else ('extra' if kind=='seat' else kind))
        self.counts[bucket]+=1
        self.stats_physical['queue_seconds']+=req['queue_seconds']
        self.stats_physical['network_seconds']+=rc['elapsed_ns']/1e9
        if kind=='seat' and rc['ok']:
            self.minutes[rc['ended'][:16]]+=1
            self.counts['formal']+=1
            self.counts[meta['block']+'/'+meta['arm']]+=1
        if rc['throttle']:self.counts['429']+=1
        if rc['usage']:self.costs[bucket].update(rc['usage'])
        else:self.counts['unknown']+=1
        self.peak=max(self.peak,req['policy']['outstanding'])
        t0=timestamp(rc['network_started']);t1=timestamp(rc['ended'])
        if self.periods and t0<=self.periods[-1][1]:
            self.periods[-1][0]=min(self.periods[-1][0],t0)
            self.periods[-1][1]=max(self.periods[-1][1],t1)
        else:self.periods.append([t0,t1])

    def remaining(self):
        if 'expansion' in self.plan and not self.b:
            # Reserve all remaining prefix seats until B fixes the true denominator.
            return max(0,8*len(self.plan['index'])+(4320 if self.mode=='wave1' else 10080)-self.committed)
        return point_forecast(self.mode,len(self.snaps),self.committed,bool(self.b))

    def reserve(self):
        return headroom(self.mode,self.current['baseline'],self.current['sample']) if self.current else D('100')

    def near(self):return self.reserve()<=2
    def threshold(self):return 16 if self.near() else (32 if self.phase==1 and not self.b else 120)
    def due(self):
        return self.credit>=self.threshold() or self.now()-self.last_poll>=600

    def wait_release(self):
        while self.now()<max(self.last_start+.45,self.control.until):
            self.io.wait([],max(self.last_start+.45,self.control.until))
            self.check_open()

    def open_request(self,ident,queued,credit,kind):
        self.check_open()
        at=self.now()
        if self.prerun:
            require(at+(185 if kind=='heartbeat' else 790)<PREVIOUS_RESET,'old window guard',Budget)
        if self.current:
            x=self.current['sample']
            require(at+ (185 if kind=='heartbeat' else 790)<x['resets_at'],'window guard',Budget)
            if kind!='heartbeat':
                require(self.reserve()>1 and at-self.last_poll<600,'stale or exhausted admission',Budget)
        reset=self.current['sample']['resets_at'] if self.current else None
        policy=dict(outstanding=len(self.net)+1,phase=self.phase,near=self.near(),cooldown_until=iso(self.control.until),
                last_sample=self.current['sample']['key'] if self.current else None)
        req=self.ledger.begin(ident,self.mode,self.segment,reset,queued,at,self.control.capacity(self.near()),self.control.lanes(self.near()),credit,policy)
        self.last_start=self.now()
        return req,self.io.send(req)

    def aux(self,kind,number,text):
        self.wait_release()
        ident=identity(f'{kind}{number:05}',0,text,dict(kind=kind),self.plan_sha)
        req,future=self.open_request(ident,self.now(),self.credit,kind)
        self.io.wait([future],None)
        rc=self.ledger.finish(req,future.result())
        self.account(rc['key'])
        self.control.record(rc)
        require(rc['ok'] and (kind!='heartbeat' or rc['text'].strip()=='OK'),'auxiliary failure '+rc['key'],
            Budget if kind=='heartbeat' and not (rc['unknown'] or rc['tool_count'] or rc['drift']) else Block)
        return rc

    def checkpoint(self,reason):
        require(not self.net and not self.pending,'non-quiescent checkpoint')
        self.check_open()
        self.probes+=1
        rc=self.aux('heartbeat',self.probes,PING)
        try:
            x=self.io.sample(rc)
            check_sample(x,rc)
        except (ValueError,KeyError,TypeError,OSError) as e:raise Budget('invalid heartbeat '+rc['key']) from e
        prior=self.c['body']['window'] if self.c else None
        baseline,why=assess(self.mode,x,self.samples,self.remaining(),reason=='startup',prior,self.partial_approval,self.prerun)
        record=dict(mode=self.mode,segment=self.segment,phase=self.phase,reason=reason,sample=x,baseline=baseline,
            credit=self.credit,remaining=self.remaining(),committed=self.committed,screened=len(self.snaps),
            stop=why,previous=sha(self.samples[-1]) if self.samples else None,exception=self.partial_approval)
        self.samples.append(record)
        self.s.put(f'quota/samples/{len(self.samples):05}.json',sealed(record))
        self.current=record;self.partial_approval=False
        self.credit=0;self.last_poll=timestamp(x['utc'])
        self.control.checkpoint()
        self.progress(force=True)
        if why:raise Budget(why)

    def verify(self,lane,i,rc):
        t=self.now()
        f=self.lean.submit(*lane.verify_args(i,rc))
        self.pending[f]=(lane,i,rc['key'],t,len(self.pending)+1)

    def collect(self):
        # Apply the same finish order as restore() and the independent cooldown audit.
        ready=[f for f in self.net if f.done()]
        for f in sorted(ready,key=lambda f: f.result()[5] if not f.exception() else float('inf')):
            l,i,req=self.net.pop(f)
            try:
                rc=self.ledger.finish(req,f.result())
                self.account(rc['key'])
                self.control.record(rc)
                if rc['ok']:self.verify(l,i,rc)
                elif rc['retryable']:l.retry(i)
                else:raise Block('delivery quarantined '+rc['key'])
            except Exception as e:self.fatal(e)
        for f in [f for f in self.pending if f.done()]:
            l,i,k,t,n=self.pending.pop(f)
            try:
                result=f.result()
                data=self.ledger.mark(k,result,t,self.now(),n)
                l.collect(i,data)
                if len(l.results)==4:l.commit()
            except Exception as e:self.fatal(e)

    def drain(self):
        while self.net or self.pending:
            self.io.wait([*self.net,*self.pending],None)
            self.collect()

    def execute_group(self,lanes):
        self.fair=Fair(lanes)
        try:
            while any(not l.done for l in lanes):
                self.collect()
                self.check_open()
                if all(l.done for l in lanes):break
                if self.due():
                    self.drain()
                    self.check_open()
                    if all(l.done for l in lanes):break
                    self.checkpoint('credit-or-clock')
                for lane in lanes:
                    if not lane.done and not lane.reqs:lane.stage()
                self.check_open()
                if all(l.done for l in lanes):break
                cap=self.control.capacity(self.near())
                gate=max(self.control.until,self.last_start+.45)
                free=len(self.net)<cap and len(self.pending)+len(self.net)<32
                if free and self.now()>=gate and not self.due():
                    lane=self.fair.pick(self.control.lanes(self.near()))
                    if lane:
                        i,ident=lane.issue()
                        req,f=self.open_request(ident,lane.queued[i],self.credit+1,'seat')
                        self.credit+=1
                        self.net[f]=(lane,i,req)
                        continue
                futures=[*self.net,*self.pending]
                until=self.last_poll+600
                if free and self.now()<gate:until=min(until,gate)
                if not futures and self.now()>=gate and not self.due():
                    raise Block('scheduler stalled')
                self.io.wait(futures,until)
        finally:
            self.drain()
        self.check_open()
        self.progress(force=True)

    def prefixes(self):
        while self.b is None:
            done,batches,batch,assigned,gaps=screen_history(self.plan['index'],self.plan['slots'],self.snaps)
            if not batch:
                if gaps:
                    self.s.put('state/shortfall.json',gap_table(self.plan,self.snaps))
                    raise Amendment('pool exhausted before 72')
                self.b=lock_b(self.plan,self.snaps)
                self.s.put('locks/B.json',self.b)
                self.s.put('locks/B_enrollment.json',self.b['body']['enrolled'])
                break
            self.execute_group([Lane(self,q,'prefix','prefix') for q in batch])
            self.checkpoint('prefix-batch')

    def suffix(self,phase):
        self.phase=phase
        b=self.b['body']
        for block in (['primary'] if phase==1 else ['primary','repeat']):
            jobs=[(x,e) for x,e in zip(self.plan['slots'],b['enrolled'])
                if (x['wave']==phase if block=='primary' else x['repeat'])]
            for n in range(0,len(jobs),4):
                lanes=[Lane(self,e['id'],block,a,x) for x,e in jobs[n:n+4] for a in x['queues'][block]['arms']]
                self.execute_group(lanes)
            if phase==2 and block=='primary':self.checkpoint('main-end')
        self.checkpoint(f'phase{phase}-end')
        if phase==1:
            self.c=lock_c(self.s,self.plan,self.b,self.samples,self.ledger)
            self.s.put('locks/C.json',self.c)

    def run(self):
        try:
            self.restore()
            path=completion(self.s,self.mode)
            if self.s.has(path):
                require(self.s.get('state/route.json')['route']==('continuous' if self.mode=='all' else 'split'),'route mismatch',Amendment)
                token=check_sha(self.s.get(path),path)
                require(self.c and self.b and token['C']==self.c['sha'] and token['B']==self.b['sha'] and
                    token['plan']==self.plan_sha and token['mode']==self.mode and
                    token['formal']==8*len(self.snaps)+(4320 if self.mode=='wave1' else 10080) and
                    token['attempts']==(self.c['body']['attempts'] if self.mode=='wave1' else len(self.ledger.order)) and
                    token['sample_count']==(self.c['body']['sample_count'] if self.mode=='wave1' else len(self.samples)) and
                    self.committed>=token['formal'],'invalid completed state')
                return
            require(not self.s.has('state/shortfall.json'),'screening amendment required',Amendment)
            self.start_segment()
            if self.mode!='wave2':
                self.prefixes()
                if not self.c:self.suffix(1)
            if self.mode!='wave1':self.suffix(2)
            self.check_open()
            expected=8*len(self.snaps)+(4320 if self.mode=='wave1' else 10080)
            require(self.committed==self.counts['formal']==expected,'total formal deliveries')
            self.s.put(path,sealed(dict(mode=self.mode,plan=self.plan_sha,B=self.b['sha'],C=self.c['sha'],
                formal=expected,attempts=len(self.ledger.order),sample_count=len(self.samples),time=iso(self.now()))))
            self.progress(force=True)
        except BaseException as error:
            self.fatal(error)
            self.drain()
            if self.segment and self.segments and self.segments[-1]['mode']==self.mode:
                status=dict(mode=self.mode,segment=self.segment,time=iso(self.now()),reason=str(error)[:240],
                    code=getattr(error,'code',1),committed=self.committed,attempts=len(self.ledger.receipts),
                    sample=sha(self.samples[-1]) if self.samples else None,credit=self.credit)
                self.s.put(f'quota/stops/{self.segment:05}-{time.time_ns()}.json',sealed(status))
                self.progress(force=True)
            raise
        finally:self.io.close()

    def progress(self,force=False):
        if self.s.synthetic and not force:return
        ix={r['id']:r for r in self.plan['index']}
        solved=[q for q,x in self.snaps.items() if x['body']['solved']]
        lost=[q for q in self.snaps if q not in solved]
        eligible=Counter(ix[q]['domain'] for q in lost)
        sources=Counter(ix[q]['source'] for q in self.snaps)
        active=sum(b-a for a,b in self.periods)
        wall=self.now()-timestamp(self.segments[0]['at']) if self.segments else 0
        seats=self.counts['formal']
        speed=seats*60/active if active>0 else 0
        finished={b:sum(self.batches_done[(q,b)]==30 for q in self.snaps) for b in ['primary','repeat']}
        enrolled=Counter(x['source'] for x in self.b['body']['private']) if self.b else {}
        lines=['# DTR v4 · 阶段 2 运行进度','',('**SYNTHETIC**' if self.s.synthetic else '**宿主运行账**')+' · '+iso(self.now(),CN),
            '',f'{self.mode} 第 {self.phase} 段，已筛 {len(self.snaps)}，已解 {len(solved)}，已锁入组 {72 if self.b else 0}。',
            '域缺口 '+canonical({d:max(0,18-eligible[d]) for d in DOM})+'。已筛来源 '+canonical(sources)+'。',
            '入组来源 '+canonical(enrolled)+f'。主块 {finished["primary"]}/72，重测 {finished["repeat"]}/12。',
            f'已交付 {seats}，轮提交 {self.committed}，峰值 {self.peak}，429 次数 {self.counts["429"]}，未明用量 {self.counts["unknown"]}。',
            f'墙钟 {seats*60/wall if wall>0 else 0:.2f} 席/分，网络活动时段 {speed:.2f} 席/分。待完成约 {self.remaining()} 席，活动 ETA {self.remaining()/speed if speed else 0:.1f} 分。',
            '','|臂|主块席/全程|重测席/全程|','|---|---:|---:|']
        lines+=[f'|{a}|{self.batches_done["primary/"+a]}/864|{self.batches_done["repeat/"+a]}/144|' for a in ARMS]
        lines+=['','按交付类别计已知用量','',canonical(dict(self.costs)),'',canonical(budget_view(self.samples))]
        lines+=['','累计排队秒与网络秒（跨席相加）',canonical({k:round(v,3) for k,v in self.stats_physical.items()}),
                '','最近十个有交付的 UTC 分钟及正式席数',canonical(dict(sorted(self.minutes.items())[-10:]))]
        if self.blocked:lines+=['',f'暂停，退出码 {getattr(self.blocked,"code",1)}，查阅封存的停止记录。']
        self.s.write('PROGRESS.md','\n'.join(lines)+'\n',replace=True)
