"""L2. Parse raw usage independently and reconstruct admission/coverage timelines."""
from common import *
from collections import Counter,defaultdict
from decimal import Decimal as D
from quota import check_sample,budget_view,EARLY_NEW_RESET,EARLY_SAMPLE_SHA

def ensure(cond,k,why):
    require(cond,'L2 '+k+' · '+why)

def independent_read(s,k,rc):
    rows=[strict_load(line) for line in s.raw('calls/'+k+'/events.jsonl').splitlines()]
    from events import METADATA_WARNING
    warning=(len(rows)>=3 and [x['type'] for x in rows[:3]]==['thread.started','item.completed','turn.started']
             and rows[1]['item'].get('type')=='error' and rows[1]['item'].get('message')==METADATA_WARNING)
    ensure((type(rc.get('metadata_warnings')) is int and rc['metadata_warnings']==1 and not rc['retryable'])
           if warning else 'metadata_warnings' not in rc,k,'metadata warning count')
    if warning:del rows[1]
    kinds=[x['type'] for x in rows]
    allowed={'thread.started','turn.started','turn.completed','turn.failed','error','item.started','item.updated','item.completed'}
    ensure(all(t in allowed for t in kinds),k,'unknown events')
    items=[x for x in rows if x['type'].startswith('item.')]
    ensure(all(x['item']['type'] in ('agent_message','reasoning') for x in items),k,'tool event')
    answers=[x['item']['text'] for x in items if x['type']=='item.completed' and x['item']['type']=='agent_message']
    ends=[x.get('usage') for x in rows if x['type']=='turn.completed']
    faults=[x for x in rows if x['type'] in ('error','turn.failed')]
    errors=[str(x.get('message') or x.get('error') or '') for x in faults]
    recovered=sum(1 for x in faults if x['type']=='error' and isinstance(x.get('message'),str)
                  and re.match(r'^Reconnecting\.\.\.\s+\d+/\d+',x['message']))
    diagnostic=' '.join(errors+[s.raw('calls/'+k+'/stderr.txt').decode()])
    limited=bool(re.search(r'\b429\b|too many requests',diagnostic,re.I))
    ensure(rc.get('reconnect_events',0)==recovered and rc['error_events']==len(faults)-recovered
           and rc['throttle']==limited and rc['agent_messages']==len(answers),k,'event classification')
    thread=[x.get('thread_id') for x in rows if x['type']=='thread.started']
    ensure(len(thread)<=1 and rc['thread']==next(iter(thread),None) and not rc['timeout'],k,'thread or timeout')
    if rc['retryable']:
        ensure(not ends and not items and errors and rc['exit_code']!=0 and all(re.search(r'429|too many requests',x,re.I) for x in errors)
               and not rc['usage'] and not rc['ok'],k,'ambiguous throttle')
        return None
    ensure(kinds[:2]==['thread.started','turn.started'] and kinds[-1]=='turn.completed' and len(ends)==1 and
        len(thread)==1 and thread[0] and kinds.count('turn.started')==1 and len(answers)==1 and
        rc['text']==answers[0] and answers[0].strip() and rc['exit_code']==0 and len(faults)==recovered
        and not rc['drift'] and not rc['tool_count'] and rc['ok'] and rc['usage_complete'] and rc['status']=='delivered',k,'delivery')
    u=ends[0]
    numbers=[u.get(tag) for tag in ('input_tokens','cached_input_tokens','output_tokens','reasoning_output_tokens')]
    ensure(all(type(i)==int and i>=0 for i in numbers),k,'invalid usage')
    incoming,cached,outgoing,reasoning=numbers
    total=incoming+outgoing
    ensure(0<=cached<=incoming and 0<=reasoning<=outgoing and outgoing>0 and u.get('total_tokens',total)==total,k,'token conservation')
    result=dict(input_tokens=incoming,cached_input_tokens=cached,output_tokens=outgoing,reasoning_output_tokens=reasoning,
                total_tokens=total,uncached_input_tokens=incoming-cached)
    ensure(rc['usage']==result and rc['total_source']==('native' if 'total_tokens' in u else 'derived'),k,'receipt usage')
    return result

def balance(samples,n,record,c,p,s,prerun=False):
    x=record['sample'];mode=record['mode']
    previous=[j for j in samples[:n] if j['mode']==mode]
    window=[j['sample'] for j in previous if j['sample']['resets_at']==x['resets_at']]
    base=window[0] if window else x
    tag=x['key']
    ensure(base==record['baseline'],tag,'baseline reset')
    stamp=timestamp(x['utc'])
    boundary=n==126 and sha(record)==EARLY_SAMPLE_SHA
    if mode=='wave2':
        ensure(c and not record['exception'],tag,'wave2 authorization')
        reset=c['body']['window']
        if boundary:
            ensure(prerun and previous and previous[-1]['sample']['resets_at']==reset==PREVIOUS_RESET
                   and stamp<reset and x['resets_at']==EARLY_NEW_RESET,tag,'early stop boundary')
        elif n>126 and sha(samples[126])==EARLY_SAMPLE_SHA:
            ensure(not prerun and reset==PREVIOUS_RESET and x['resets_at']==EARLY_NEW_RESET
                   and record['segment']>8 and (n!=127 or record['reason']=='startup'),tag,'early resume')
        else:ensure((prerun and reset==PREVIOUS_RESET==x['resets_at'] and stamp<reset) or
               (not prerun and stamp>=reset and x['resets_at']>reset),tag,'wave2 window')
    if previous and (mode=='wave2' or not record['stop']):
        old=previous[-1]['sample']
        if old['resets_at']!=x['resets_at']:
            if mode=='wave2':
                ensure((boundary or (not prerun and record['reason']=='startup')) and old['resets_at']==reset==PREVIOUS_RESET
                       and old['utc']<x['utc'],tag,'unapproved rollover')
            else:ensure(record['exception'] and mode=='wave1' and stamp>=old['resets_at'] and record['reason']=='startup' and
                   s.get(f"quota/approved-wave1-{int(old['resets_at'])}.json")==dict(plan_sha=plan_id(p),expired=old['resets_at'],
                   action='continue unfinished wave1 only',delta=43,cap=68,approved_by_user=True),tag,'unapproved new baseline')
        else:ensure(old['used_percent']<=x['used_percent'] and old['utc']<x['utc'],tag,'same-window reversal')
    if mode=='all' and not previous and not record['stop']:
        ensure(x['used_percent']<=5 and x['resets_at']>PREVIOUS_RESET and stamp>=PREVIOUS_RESET,tag,'all not fresh')
    if mode=='wave1' and not previous and not record['stop']:
        ensure(x['resets_at']==PREVIOUS_RESET and stamp<PREVIOUS_RESET,tag,'wrong wave1 window')
    delta,cap={'wave1':(43,68),'wave2':(98,98) if prerun else (50,65),'all':(70,80)}[mode]
    if mode=='wave2' and prerun and record['segment']<p.get('old98_from_segment',1):
        delta,cap=90,90
    if mode=='wave1':
        if record['segment']<=p.get('expansion',{}).get('prior_segments',0):
            delta,cap=35,60
        elif record['segment']<p.get('wave1_budget_from_segment',1):
            delta,cap=42,68
    left=min(D(str(base['used_percent']))+delta,D(cap))-D(str(x['used_percent']))
    if mode=='wave2':
        reason=''
        if boundary:reason='old window not verified'
        elif x['used_percent']>=cap:reason='absolute weekly limit'
        elif D(str(x['used_percent']))-D(str(base['used_percent']))>=delta:reason='net weekly limit'
        elif any(z['used_percent']>=100 for z in x['short']):reason='short window exhausted'
        elif left<=1:reason='1 pp safety reserve'
        elif not prerun and record['reason']=='startup' and left<D(5)*record['remaining']/880+2:
            reason='forecast plus 2 pp unavailable'
        elif x['resets_at']-stamp<=790:reason='reset too close'
        ensure(reason==record['stop'],tag,'wave2 stop mismatch')
    if record['stop']=='forecast plus 2 pp unavailable':
        ensure(record['reason']=='startup' and left<D(5)*record['remaining']/880+2,tag,'spurious forecast stop')
    if not record['stop']:
        ensure(left>1 and all(z['used_percent']<100 for z in x['short']) and x['resets_at']-stamp>790,tag,'past stop')
        if record['reason']=='startup' and not prerun:
            ensure(left>=D(5)*record['remaining']/880+2,tag,'forecast guard')
    return left

def close_enough(x,y,tol=2e-6):
    return abs(x-y)<=tol

def audit_costs(e,scope='partial'):
    l=e.ledger;s=e.s
    samples=e.samples
    seq={h['sample']['key']:i for i,h in enumerate(samples)}
    ensure(len(seq)==len(samples),'heartbeat','duplicate')
    ensure(set(s.files('calls/**/*.jsonl'))=={'calls/'+k+'/events.jsonl' for k in l.order},'calls','unregistered JSONL')
    ensure(not s.files('*.jsonl') and not any(s.files(d+'/**/*.jsonl') for d in
        ('state','quota','rounds','frozen','config','locks','audit','results','figures')),'evidence','unregistered JSONL outside attempts')
    expected={'heartbeat':0,'smoke':0}
    windows={};segments=e.segments
    from prepare import runtime_matches,META_KEY,META_LOCK,metadata_evidence
    unsampled=0
    runtime=segments[0]['runtime'] if segments else None
    if segments:
        ensure(s.get('state/route.json')==dict(route='continuous' if segments[0]['mode']=='all' else 'split',plan=e.plan_sha),'route','changed')
    for j,z in enumerate(segments):
        ensure(z['seq']==j+1 and runtime_matches(e.plan,j+1,runtime,z['runtime']) and z['prior']==(sha(segments[j-1]) if j else None) and
            z['plan']==e.plan_sha and z['runtime']['model']==MODEL and z['runtime']['effort']=='low' and
            z['runtime']['synthetic']==s.synthetic,'segment '+str(j+1),'runtime drift')
        ensure((z['mode']=='all')==(segments[0]['mode']=='all') and
            (j==0 or segments[j-1]['mode']!='wave2' or z['mode']=='wave2'),'route','mode order')
    ledgers=defaultdict(Counter);traffic=[];usage_by_key={}
    labels={r['id']:r for r in e.plan['index']}
    attempted=Counter();last=None;current=None;credit=0;remaining=99
    seen_thread=set();admissions=[];rate=[];cost=Counter()
    stats=Counter();batches=set();active=set();phase=None;lastseg=0;stage=None
    level=0;streak=0;failures=0;cool=0;dirty=False;healthy=0;best=0
    def expire(stamp):
        nonlocal level,streak,failures,cool,dirty,healthy
        expired=[a for a in active if timestamp(l.receipts[a]['ended'])<=stamp]
        for a in sorted(expired,key=lambda a:(l.receipts[a]['ended'],l.requests[a]['started'])):
            active.remove(a)
            prior=l.receipts[a]
            if prior['throttle']:
                streak+=1;dirty=True;healthy=0
                failures=failures+1 if prior['retryable'] else 0
                level=max(level,min(streak,2))
                index=int(a.rsplit('-a',1)[1])
                floor=(15,30,60)[min(2,max(index,streak-1))]
                delay=max(prior['retry_after'],floor+2*int(H('cooldown',a)[:4],16)/65535)
                cool=max(cool,timestamp(prior['ended'])+delay)
                rate.append([a,delay,level])
                if prior['retryable']:ensure(index<3 and failures<=3,a,'429 circuit breaker')
            else:streak=failures=0
            # Like Control.record + checkpoint, count a heartbeat after its own result.
            if a in seq or (not s.synthetic and a==META_KEY):
                healthy=0 if dirty else healthy+1
                if healthy>=2:level=max(0,level-1);healthy=0
                dirty=False
    completed_points=sorted(timestamp(check_sha(s.get(k),k)['barrier']) for k in s.files('rounds/*.json'))
    import bisect
    prior_network=None
    latest_check=None
    for k in sorted(l.requests,key=lambda k:(l.requests[k]['started'],k)):
        req=l.requests[k];rc=l.receipts[k];i=req['identity'];m=i['meta']
        kind=m['kind'];seg=req['segment'];mode=req['mode'];stamp=timestamp(req['started'])
        start=timestamp(rc['network_started']);end=timestamp(rc['ended'])
        ensure(1<=seg<=len(segments) and seg>=lastseg and segments[seg-1]['mode']==mode and
            segments[seg-1]['at']<=req['started'],k,'wrong segment')
        ensure(stamp-.000002<=start<=end and timestamp(req['queued'])<=stamp+.000002 and
            close_enough(req['queue_seconds'],stamp-timestamp(req['queued'])) and
            type(rc['elapsed_ns'])==int and rc['elapsed_ns']>=0 and close_enough(rc['elapsed_ns']/1e9,end-start,.5),k,'wall times')
        ensure(last is None or stamp-last>=.44999,k,'stagger')
        ensure(prior_network is None or start-prior_network>=.4,k,'actual process stagger')
        prior_network=start
        last=stamp
        if rc['thread']:
            ensure(rc['thread'] not in seen_thread,k,'reused thread')
            seen_thread.add(rc['thread'])
        u=independent_read(s,k,rc)
        usage_by_key[k]=u
        expire(stamp)
        ensure(stamp+.000002>=cool,k,'429 cooldown')
        if seg!=lastseg:
            ensure(kind=='heartbeat' and not active,k,'restart without heartbeat')
            lastseg=seg;current=None;stage='start';credit=0;remaining=99;phase=None;batches.clear()
        cap=min((16,12,8)[level],8 if remaining<=2 else 16)
        policy=req['policy']
        ensure(0<len(active)+1<=16 and req['cap']==cap and
            req['lanes']==(2 if level==2 or remaining<=2 else 4) and len(active)<cap and
            policy['near']==(remaining<=2) and policy['outstanding']<=cap,k,'concurrency policy')
        best=max(best,len(active)+1)
        ensure(req['window']==(current['sample']['resets_at'] if current else None) and
               policy['last_sample']==(current['sample']['key'] if current else None),k,'window association')
        if kind in expected:
            expected[kind]+=1
            ensure(k==f'{kind}{expected[kind]:05}-a0' and not active,k,'auxiliary order or overlap')
        if kind=='heartbeat':
            ensure(latest_check is None or latest_check<=stamp+.000002,k,'heartbeat before verifier drain')
        # Segment 6 stopped after delivery, before sample collection. Never grant credit.
        if kind=='heartbeat' and not s.synthetic and k==META_KEY:
            ensure(s.has(META_LOCK) and k not in seq and stage=='start' and seg==6 and mode=='wave2'
                   and segments[5]['prerun'] is True and req['credit']==credit==0 and len(usage_by_key)==5681
                   and expected['heartbeat']==93 and rc['text'].strip()=='OK' and rc['metadata_warnings']==1
                   and bisect.bisect_right(completed_points,stamp)*4==5584,k,'interrupted startup')
            metadata_evidence(s)
            unsampled=1
            stage='stopped'
            windows[k]=PREVIOUS_RESET
        elif kind=='heartbeat':
            ensure(k in seq and req['credit']==credit,k,'heartbeat credit')
            n=seq[k];record=samples[n];x=record['sample']
            ensure(n+1+unsampled==expected['heartbeat'] and record['credit']==credit and record['segment']==seg and
                record['mode']==mode and record['phase']==policy['phase'] and (record['reason']=='startup')==(stage=='start') and
                record['previous']==(sha(samples[n-1]) if n else None),k,'checkpoint chain')
            delivered=bisect.bisect_right(completed_points,stamp)*4
            ensure(record['committed']==delivered,k,'checkpoint count')
            if record['reason']=='startup':
                count=record['screened']
                top=8*(count if count>=103 else 103)
                if phase==2 or mode=='wave2' or (e.b and count==len(e.snaps) and delivered>=8*count):
                    top=8*count
                target=top+(4320 if mode=='wave1' else 10080)
                candidates={max(0,target-delivered),max(0,8*max(103,count)+(4320 if mode=='wave1' else 10080)-delivered)}
                expansion=e.plan.get('expansion')
                if expansion and seg>expansion['prior_segments'] and mode=='wave1' and not (e.b and count==len(e.snaps) and delivered>=8*count):
                    candidates={max(0,8*len(e.plan['index'])+4320-delivered)}
                ensure(record['remaining'] in candidates,k,'startup forecast')
            check_sample(x,rc)
            early=segments[seg-1].get('prerun',False)
            if mode=='wave2':
                ensure(type(early)==bool and 'prerun' in segments[seg-1] and e.c and
                       record['screened']==len(e.snaps) and record['remaining']==8*len(e.snaps)+10080-delivered
                       and policy['phase']==2,k,'wave2 segment or denominator')
            ensure(stage!='stopped',k,'heartbeat after stop')
            remaining=balance(samples,n,record,e.c,e.plan,s,early)
            current=record
            credit=0;batches.clear()
            if stage=='start':stage='smoke'
            if record['stop']:stage='stopped'
            windows[k]=x['resets_at']
        else:
            ensure(current and not current['stop'] and stamp-timestamp(current['sample']['utc'])<600.000002 and
                    stamp+790<current['sample']['resets_at'],k,'stale reading or crossing reset')
            windows[k]=req['window']
            if kind=='smoke':
                ensure(stage=='smoke',k,'extra smoke')
                stage='armed'
            else:
                ensure(stage=='armed' and kind=='seat',k,'seat without smoke')
                phase=policy['phase']
                b=m['block'];name=k.rsplit('-a',1)[0]
                ensure(phase==(1 if b=='prefix' or (b=='primary' and m['slot']<=36) else 2)
                    and (mode=='all' or mode==f'wave{phase}'),k,'phase crossover')
                credit+=1
                if b=='prefix':batches.add(m['question'])
                limit=16 if remaining<=2 else (32 if b=='prefix' else 120)
                ensure(len(batches)<=4 and req['credit']==credit<=limit,k,'overissued checkpoint')
                if i['attempt']:
                    prev=l.receipts[name+f"-a{i['attempt']-1}"]
                    ensure(prev['retryable'] and prev['ended']<=req['started'],k,'illegal retry')
                if rc['ok']:
                    attempted[name]+=1
                    ensure(attempted[name]==1,k,'duplicate logical delivery')
                    if k in l.checks:
                        ch=l.checks[k]['body']
                        ensure(ch['item'][0]['usage']==u and ch['item'][0]['req_sha']==rc['request_sha'] and
                            close_enough(ch['lean_wall'],timestamp(ch['verified_at'])-timestamp(ch['lean_started'])) and
                            1<=ch['backlog']<=32,k,'Lean/usage link')
                    stats['formal']+=1
                else:stats['extra']+=1
        if k in l.checks:
            latest_check=max(latest_check or 0,timestamp(l.checks[k]['body']['verified_at']))
        active.add(k)
        family='auxiliary' if kind!='seat' else ('formal' if rc['ok'] else 'extra')
        bucket=[family,'physical','kind/'+kind,'mode/'+mode,'window/'+str(windows[k]),'wave/'+str(policy['phase'])]
        if kind=='seat':
            q=m['question'];b=m['block'];a=m['arm']
            bucket+=['cohort/'+q[:3],'question/'+q,'block/'+b,'question_block/'+q+'/'+b,'source/'+labels[q]['source'],'domain/'+labels[q]['domain'],
                'arm/'+b+'/'+a,'round/'+rid(q,b,a,m['round']), 'question_arm/'+q+'/'+b+'/'+a]
        if u:cost.update(u)
        for label in bucket:
            line=ledgers[label]
            line['attempts']+=1
            if u:line.update(u)
            else:line['unknown']+=1
        traffic.append(dict(k=k,kind=kind,at=start,end=end,queued=req['queue_seconds'],mode=mode,
            wave=policy['phase'],cap=cap,retry=rc['retryable'],status=rc['status'],
            lean=(l.checks[k]['body']['backlog'] if k in l.checks else None)))
    expire(float('inf'))
    ensure(len(samples)+unsampled==expected['heartbeat'],'heartbeats','unpaired quota')
    if scope!='partial':
        ensure(len(attempted)==stats['formal']==e.committed and len(l.order)==stats['formal']+stats['extra']+sum(expected.values()),'total','physical accounting')
        ensure(current and not current['stop'] and current['reason']==('phase1-end' if scope=='wave1' else 'phase2-end'),'last quota','missing end sample')
    if stats['extra']:ensure(ledgers['extra']['unknown']==stats['extra'],'extras','unknown cost')
    ensure(not ledgers['formal']['unknown'] and not ledgers['auxiliary']['unknown'],'usage','missing required usage')
    for label in ('formal','extra','auxiliary','physical'):
        for field in FIELDS:
            if not ledgers[label]['unknown']:ledgers[label].setdefault(field,0)
    return dict(denominator=len(l.order),passed=len(l.order),anomalies=0,unknown=ledgers['physical']['unknown'],
        peak=best,attempts=len(l.order),formal=stats['formal'],extra=stats['extra'],auxiliary=sum(expected.values()),
        heartbeats=expected['heartbeat'],smokes=expected['smoke'],ledgers=dict(ledgers),traffic=traffic,backoff=rate,
        windows=budget_view(samples),known=dict(cost),cost_by_attempt_sha=sha(usage_by_key),runtime=runtime)
