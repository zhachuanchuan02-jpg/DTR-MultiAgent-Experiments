"""Fail-closed JSONL grammar and physical-attempt evidence. No CLI imports."""
from common import *
from collections import defaultdict

def redact(s):
    s=re.sub(r'(?i)(?:bearer\s+|sk-|eyJ[\w-]+\.|(?:api[_-]?key|token|authorization|cookie|password|secret)[= :]+)[^\s]+','[redacted]',s)
    return re.sub(r'(?i)/Users/[^/\s]+','/Users/[redacted]',s)

def usage(u):
    if not isinstance(u,dict) or not all(type(u.get(k))==int and u[k]>=0 for k in FIELDS[:4]):return None
    a,b,c,d=[u[k] for k in FIELDS[:4]]
    if b>a or d>c or type(u.get('total_tokens',a+c))!=int or u.get('total_tokens',a+c)!=a+c:return None
    return dict(zip(FIELDS,(a,b,c,d,a+c,a-b)))

METADATA_WARNING='Model metadata for `gpt-6.3-astra` not found. Defaulting to fallback metadata; this can degrade performance and cause issues.'

def parse_log(raw,code,timeout=False,stderr=''):
    threads=[];messages=[];ends=[];errors=[];reasons=[];tools=[];unknown=[]
    metadata_warnings=0;reconnects=0;fatal_errors=[]
    explicit=[];kinds=[];started=0;partial=False;seen_item=False;models=[];efforts=[]
    for idx,line in enumerate(raw.splitlines()):
        try:
            ev=strict_load(line)
            if not isinstance(ev,dict) or not isinstance(ev.get('type'),str) or not isinstance(ev.get('item',{}),dict):
                raise ValueError()
        except (UnicodeError,ValueError):
            unknown.append([idx,'invalid JSONL'])
            continue
        tag=ev['type']
        item=ev.get('item',{})
        kinds.append(tag)
        if tag=='thread.started':threads.append(ev.get('thread_id'))
        elif tag=='turn.started':started+=1
        elif tag=='turn.completed':ends.append(ev.get('usage'))
        elif tag in ('error','turn.failed'):
            errors.append(str(ev.get('message') or ev.get('error') or ''))
            msg=ev.get('message')
            if tag=='error' and isinstance(msg,str) and re.match(r'^Reconnecting\.\.\.\s+\d+/\d+',msg):
                reconnects+=1
            else:fatal_errors.append(errors[-1])
        elif tag in ('item.started','item.updated','item.completed'):
            seen_item=True
            if (idx==1 and kinds==['thread.started','item.completed'] and
                item.get('type')=='error' and item.get('message')==METADATA_WARNING):
                metadata_warnings=1
                kinds.pop()  # Still inspect truncation, model and effort below.
            elif item.get('type')=='agent_message':
                partial=True
                if tag=='item.completed':messages.append(item.get('text',''))
            elif item.get('type')!='reasoning':tools.append([idx,str(item.get('type'))])
        elif re.search('tool|command|file_change|search|shell|exec',tag):tools.append([idx,tag])
        else:unknown.append([idx,tag])
        for ob in (ev,item):
            if ob.get('truncated') is not None:
                if type(ob['truncated'])!=bool:unknown.append([idx,'bad truncation'])
                else:explicit.append(ob['truncated'])
            if ob.get('finish_reason') is not None:reasons.append(str(ob['finish_reason']))
            if ob.get('model') is not None:models.append(str(ob['model']))
            for f in ('reasoning_effort','model_reasoning_effort','effort'):
                if ob.get(f) is not None:efforts.append(str(ob[f]))
    limited=any(x in ('max_tokens','length','max_output_tokens','token_limit') for x in reasons)
    truncated=True if limited or True in explicit else (False if False in explicit or any(x in ('stop','completed','end_turn') for x in reasons) else None)
    origin='explicit' if explicit else ('finish_reason' if truncated is not None else 'unknown')
    done=len(ends)==1
    cost=usage(ends[0]) if done else None
    thread=threads[0] if len(threads)==1 and isinstance(threads[0],str) and threads[0] else None
    text=messages[-1] if messages and isinstance(messages[-1],str) else ''
    problem=' '.join(errors+[stderr])
    throttled=bool(re.search(r'(?i)(?:\b429\b|too many requests)',problem))
    hints=re.findall(r'(?i)(?:retry[-_ ]after|try again in|retry in)[\s:=]+(\d+(?:\.\d+)?)\s*(ms|milliseconds?|minutes?|mins?|m|hours?|h|seconds?|s)?',problem)
    wait=max([0.0]+[float(t)*(.001 if u.lower().startswith('ms') or u.startswith('milli') else 60 if u.startswith('m') else 3600 if u.startswith('h') else 1) for t,u in hints])
    drift=any(x!=MODEL for x in models) or any(x!='low' for x in efforts)
    clean=not (timeout or tools or unknown or drift)
    ordered=bool(kinds and kinds[:2]==['thread.started','turn.started'] and kinds[-1]=='turn.completed')
    ok=bool(clean and code==0 and thread and started==1 and ordered and done and cost and cost['output_tokens']>0 and
        len(messages)==1 and text.strip() and not fatal_errors)
    # A failed CLI still needs the original evidence of unambiguous non-delivery.
    retryable=bool(clean and throttled and code!=0 and errors and not partial and not seen_item and not ends and
        len(threads)<=1 and started<=1 and not re.search(r'(?i)timeout|timed out|unknown|disconnect|paid|usage|billed|reset by peer|network|broken pipe',problem)
        and all(re.search(r'(?i)\b429\b|too many requests',x) for x in errors))
    return dict(ok=ok,exit_code=code,timeout=timeout,thread=thread,text=text,agent_messages=len(messages),
        usage=cost,usage_complete=bool(cost),total_source=('native' if 'total_tokens' in ends[0] else 'derived') if cost else None,
        tool_count=len(tools),tools=tools,unknown=unknown,error_events=len(fatal_errors),finish_reasons=reasons,
        truncated=truncated,truncated_source=origin,throttle=throttled,retryable=retryable,retry_after=wait,
        model_seen=sorted(set(models)),effort_seen=sorted(set(efforts)),drift=drift,
        **({'metadata_warnings':1} if metadata_warnings else {}),
        **({'reconnect_events':reconnects} if reconnects else {}))

def identity(name,n,prompt,meta,plan_sha):
    ping=meta['kind']=='heartbeat'
    return dict(key=name+'-a'+str(n),logical=logic(name),attempt=n,plan=plan_sha,
        argv=argv(ping),prompt=prompt,prompt_sha=sha(prompt),meta=meta)

def context_status(rc):
    if rc['ok']:return 'delivered'
    if rc['retryable']:return '429-no-delivery'
    return 'blocked'

class Ledger:
    def __init__(self,s,plan_sha):
        self.s=s; self.plan_sha=plan_sha
        self.used=set()
        self.receipts={}
        self.requests={}
        self.by_name=defaultdict(list)
        self.seen_versions=set()
        self.order=[]
        self.checks={}
    def index(self,req,rc):
        ident=req['identity']
        k=ident['key']
        require(rc['key']==k and k not in self.receipts and rc['request_sha']==sha(ident),'identity '+k)
        if rc['thread']:
            require(rc['thread'] not in self.used,'reused thread '+k)
            self.used.add(rc['thread'])
        self.seen_versions.update(rc['model_seen'])
        self.receipts[k]=rc
        self.requests[k]=req
        self.by_name[k.rsplit('-a',1)[0]].append(k)
        self.order.append(k)
    def begin(self,ident,mode,segment,reset,queued,at,cap,lanes,credit,policy):
        k=ident['key']
        require(re.fullmatch(r'[A-Za-z0-9_-]+',k) and k not in self.requests,'invalid attempt '+k)
        empty()
        req=dict(identity=ident,mode=mode,segment=segment,window=reset,queued=iso(queued),
            started=iso(at),queue_seconds=round(at-queued,6),cap=cap,lanes=lanes,credit=credit,policy=policy)
        self.s.put('state/intents/'+k+'.json',dict(key=k,sha=sha(req)))
        self.s.directory('calls/'+k,exclusive=True)
        self.s.put('calls/'+k+'/request.json',req)
        return req
    def finish(self,req,wire):
        raw,err,code,timeout,elapsed,end,network_start=wire
        ident=req['identity'];k=ident['key']
        d='calls/'+k+'/'
        stderr=redact(err.decode('utf-8','replace'))
        self.s.write(d+'events.jsonl',raw)
        self.s.write(d+'stderr.txt',stderr)
        rc=parse_log(raw,code,timeout,stderr)
        rc.update(key=k,started=req['started'],ended=iso(end),network_started=iso(network_start),
            elapsed_ns=elapsed,events_sha=sha(raw),stderr_sha=sha(stderr),request_sha=sha(ident),
            request_file_sha=sha(req),status=context_status(rc))
        self.s.put(d+'receipt.json',rc)
        self.index(req,rc)
        empty()
        return rc
    def mark(self,k,result,t0,t1,backlog):
        data=sealed(dict(key=k,receipt=sha(self.receipts[k]),verified_at=iso(t1),lean_started=iso(t0),
            lean_wall=round(t1-t0,6),backlog=backlog,item=result))
        self.s.put('calls/'+k+'/check.json',data)
        self.checks[k]=data
        return data
    def replay(self):
        calls={p.name for p in self.s.path('calls').iterdir() if p.name!='.DS_Store'}
        intents={Path(x).stem for x in self.s.files('state/intents/*.json')}
        names=sorted(calls|intents)
        for k in names:
            d='calls/'+k+'/'
            require(k in calls and k in intents and self.s.has(d+'receipt.json'),'unresolved intent '+k)
            req=self.s.get(d+'request.json'); rc=self.s.get(d+'receipt.json')
            i=req['identity']
            require(k==i['key'] and i['plan']==self.plan_sha and self.s.get('state/intents/'+k+'.json')==dict(key=k,sha=sha(req)),'intent drift '+k)
            raw=self.s.raw(d+'events.jsonl');stderr=self.s.raw(d+'stderr.txt')
            require(rc['request_file_sha']==sha(req) and rc['started']==req['started'] and rc['events_sha']==sha(raw)
                    and rc['stderr_sha']==sha(stderr),'receipt files '+k)
            require(i==identity(k.rsplit('-a',1)[0],i['attempt'],i['prompt'],i['meta'],self.plan_sha),'argv drift '+k)
            parsed=parse_log(raw,rc['exit_code'],rc['timeout'],stderr.decode())
            require(all(rc.get(a,object())==v for a,v in parsed.items()) and
                    rc.get('reconnect_events',0)==parsed.get('reconnect_events',0) and
                    canonical(rc.get('metadata_warnings'))==canonical(parsed.get('metadata_warnings')) and
                    ('metadata_warnings' in rc)==('metadata_warnings' in parsed) and
                    rc['status']==context_status(parsed),'event mismatch '+k)
            self.index(req,rc)
            if self.s.has(d+'check.json'):
                check=self.s.get(d+'check.json')
                require(check_sha(check,k)['receipt']==sha(rc) and check['body']['key']==k and rc['ok'],'verification seal '+k)
                self.checks[k]=check
            expected={'request.json','events.jsonl','stderr.txt','receipt.json'}|({'check.json'} if k in self.checks else set())
            require({p.name for p in self.s.path('calls/'+k).iterdir() if p.name!='.DS_Store'}==expected,'unregistered evidence '+k)
        self.order.sort(key=lambda k:self.requests[k]['started'])
        for name,keys in self.by_name.items():
            require(len(keys)<=4 and keys==[name+f'-a{i}' for i in range(len(keys))],'attempt ordering '+name)
            for j,k in enumerate(keys):
                i=self.requests[k]['identity'];rc=self.receipts[k]
                require(i['attempt']==j and self.requests[keys[0]]['identity']['prompt']==i['prompt']
                    and self.requests[keys[0]]['identity']['meta']==i['meta'],'changed retry '+k)
                require(rc['retryable'] if j<len(keys)-1 else rc['ok'] or rc['retryable'],'unresolved delivery '+k)
        return self
