#!/usr/bin/env python3
"""Host only. Never imports or opens the probe set."""
import sys
sys.dont_write_bytecode=True
from core import *
import subprocess, threading

FLAGS='shell_tool unified_exec unified_exec_tty shell_snapshot apps plugins multi_agent computer_use image_generation hooks memories'.split()
MODEL='gpt-6.3-astra'
FIELDS=['input_tokens','cached_input_tokens','output_tokens','reasoning_output_tokens']
BAN='Do not call tools, shell, MCP, commands, files, search, network or Lean. Respond directly in plain text only.\n'
PING='Reply OK only.'
TAGS=['STRATEGY','NEW_FACT','LEMMA_NAME','LEMMA_PROOF','PROOF']
SMOKE=BAN+"""Solve the synthetic Lean 4 goal ∀ n : ℕ, n + 0 = n. Use exactly five standalone markers, once each, in order, each followed by a nonempty line. No fences.
STRATEGY
brief idea
NEW_FACT
NONE
LEMMA_NAME
NONE
LEMMA_PROOF
NONE
PROOF
tactics only, e.g. intro n; rfl"""
BASE=AUDIT/'baseline_live.json'
STOP=AUDIT/'quota_stop.json'
SM=AUDIT/'smoke_host.json'
CALLS=DATA/'calls'
def argv(ping):
    args=['codex','exec','-m',MODEL,'-c','model_reasoning_effort="low"']
    if not ping:args.append('--ephemeral')
    for flag in FLAGS:args.extend(['--disable',flag])
    return args+['-c','web_search="disabled"','--ignore-user-config','--ignore-rules','--skip-git-repo-check','--json','-s','read-only','-C',str(WORK),'-']
def five(s):
    a=re.split(r'(?m)^[ \t]*('+'|'.join(TAGS)+r')[ \t]*\r?$',s)
    return not a[0].strip() and a[1::2]==TAGS and all(x.strip() for x in a[2::2])
def inspect_events(raw,code,timeout=False,stderr=''):
    tools=set();unknown=[];answers=[];errs=[];ends=[];threads=[];reasons=[]
    for idx,line in enumerate(raw.splitlines()):
        try:
            e=json.loads(line)
            if not isinstance(e,dict):raise ValueError()
        except ValueError:
            unknown.append('invalid JSON');continue
        t=e.get('type','')
        item=e.get('item') or {}
        kind=item.get('type','')
        if t=='thread.started':threads.append(e.get('thread_id'))
        elif t=='turn.completed':ends.append(e.get('usage') or {})
        elif t in ('error','turn.failed'):
            errs.append(str(e.get('message') or e.get('error','')))
        elif t in ('item.started','item.updated','item.completed'):
            if kind=='agent_message':
                if t=='item.completed':answers.append(item.get('text',''))
            elif kind!='reasoning':tools.add((kind,item.get('id',idx)))
        elif t!='turn.started':
            if re.search('tool|command|file_change|search|shell|exec',t):tools.add((t,idx))
            else:unknown.append(t)
        for obj in (e,item):
            if obj.get('finish_reason') is not None:reasons.append(str(obj['finish_reason']))
            if obj.get('truncated') is True:reasons.append('length')
    u=ends[-1] if ends else {}
    usage={k:u.get(k) for k in FIELDS}
    valid=all(type(x)==int and x>=0 for x in usage.values())
    if valid:
        valid=usage['cached_input_tokens']<=usage['input_tokens'] and usage['reasoning_output_tokens']<=usage['output_tokens']
        usage.update(total_tokens=usage['input_tokens']+usage['output_tokens'],
                     uncached_input_tokens=usage['input_tokens']-usage['cached_input_tokens'])
        valid=valid and u.get('total_tokens',usage['total_tokens'])==usage['total_tokens']
    else: usage.update(total_tokens=None,uncached_input_tokens=None)
    msg=' '.join(errs+[stderr])
    throttle=timeout or bool(re.search(r'(?i)\b429\b|rate.limit|too many requests|timed?\s*out|timeout',msg))
    truncated=True if any(x in ('max_tokens','length','max_output_tokens','token_limit') for x in reasons) else (False if reasons else None)
    ok=code==0 and not timeout and len(ends)==1 and valid and not tools and not unknown and len(threads)==1 and bool(threads[0])
    return dict(ok=ok,exit_code=code,timeout=timeout,throttle=throttle,
                retryable=throttle and not tools and not unknown and not ends,
                thread=threads[0] if len(threads)==1 else None,usage=usage,tool_count=len(tools),
                unknown=unknown,error_events=len(errs),text=answers[-1] if answers else '',
                truncated=truncated,finish_reasons=reasons,usage_complete=valid)
def clean(s):
    return re.sub(r'(?i)(?:bearer |sk-|eyJ[\w-]+\.|(?:api[_-]?key|token|authorization)[= :]+)\S+','[redacted]',s)
def execute(key,prompt,meta):
    """Write intent before starting. A missing receipt is never retried blindly."""
    ping=meta['kind']=='heartbeat'
    d=CALLS/key
    args=argv(ping)
    identity=dict(key=key,argv=args,meta=meta,prompt=prompt)
    if (d/'receipt.json').exists():
        require(read(d/'request.json')['identity']==identity,'request mismatch '+key)
        return replay(d)
    require(not d.exists(),'unfinished attempt, inspect '+key)
    require(not STOP.exists() and not list(WORK.iterdir()),'dispatch blocked')
    d.mkdir(parents=True)
    started=now()
    put(d/'request.json',dict(identity=identity,started=started))
    t=time.monotonic_ns();timeout=False
    try:
        p=subprocess.run(args,cwd=WORK,input=prompt.encode(),capture_output=True,start_new_session=True,timeout=180 if ping else 600)
        code=p.returncode;out=p.stdout;err=p.stderr
    except subprocess.TimeoutExpired as exc:
        code=124;timeout=True;out=exc.stdout or b'';err=exc.stderr or b''
    except OSError as exc:
        code=127;out=b'';err=str(exc).encode()
    elapsed=time.monotonic_ns()-t
    raw=out.decode('utf-8','replace');stderr=clean(err.decode('utf-8','replace'))
    write(d/'events.jsonl',raw);write(d/'stderr.txt',stderr)
    result=inspect_events(raw,code,timeout,stderr)
    result.update(started=started,ended=now(),elapsed_ns=elapsed,key=key,events_sha=sha(raw),
                  request_sha=sha(identity),stderr_sha=sha(stderr))
    put(d/'receipt.json',result)
    require(not list(WORK.iterdir()),'working directory changed')
    return result
def replay(d):
    a=read(d/'request.json');b=read(d/'receipt.json')
    raw=(d/'events.jsonl').read_bytes().decode()
    err=(d/'stderr.txt').read_bytes().decode()
    require(sha(a['identity'])==b['request_sha'] and a['started']==b['started'] and
            b['key']==a['identity']['key']==d.name and sha(raw)==b['events_sha'] and sha(err)==b['stderr_sha'],'receipt seal')
    parsed=inspect_events(raw,b['exit_code'],b['timeout'],err)
    require(all(b[k]==v for k,v in parsed.items()),'event drift')
    return b
def session_sample(receipt,root=None):
    tid=receipt['thread']
    require(re.fullmatch(r'[a-fA-F0-9-]{32,36}',tid or ''),'no heartbeat thread id')
    root=root or Path.home()/'.codex/sessions'
    start=datetime.datetime.fromisoformat(receipt['started'])
    for p in root.glob('*/*/*/*-'+tid+'.jsonl'):
        if p.is_symlink():continue
        found=None
        with p.open('rb') as f:
            for line in f:
                if b'"rate_limits"' not in line or b'"token_count"' not in line:continue
                try:e=json.loads(line)
                except ValueError:continue
                a=e.get('payload',{});rl=a.get('rate_limits') or {};w=rl.get('primary') or {}
                if a.get('type')!='token_count' or rl.get('limit_id') not in ('codex',None):continue
                if w.get('window_minutes')!=10080 or not isinstance(w.get('resets_at'),(float,int)):continue
                stamp=datetime.datetime.fromisoformat(e['timestamp'].replace('Z','+00:00'))
                if stamp<start-datetime.timedelta(milliseconds=2):continue
                value=w.get('used_percent')
                if isinstance(value,(int,float)) and 0<=value<=100:
                    found=dict(key=receipt['key'],thread=tid,timestamp=e['timestamp'],used_percent=value,
                               window_minutes=10080,resets_at=w['resets_at'])
        if found:return found
def limit(b,s):
    if b['resets_at']!=s['resets_at'] or s['used_percent']<b['used_percent']:return 'quota window changed'
    if s['used_percent']>=15:return 'weekly >= 15%'
    if s['used_percent']-b['used_percent']>=8:return 'increase >= 8 points'
def guard(b,s):
    reason=limit(b,s)
    if reason:
        put(STOP,dict(baseline=b,sample=s,reason=reason,time=now()))
        raise RuntimeError(reason)
def heartbeat(key):
    file=BASE if key=='baseline' else DATA/'quota'/(key+'.json')
    if file.exists():
        sample=read(file)
        r=replay(CALLS/key)
        require(r['ok'] and r['thread']==sample['thread'] and sample['window_minutes']==10080,'invalid cached quota sample')
    else:
        r=execute(key,PING,dict(kind='heartbeat'))
        require(r['ok'] and r['text'].strip()=='OK','heartbeat failed, see host/calls/'+key)
        sample=session_sample(r)
        if not sample:
            time.sleep(2)
            sample=session_sample(r)
        require(sample,'no fresh matching primary 7-day sample, dispatch blocked')
        pin(file,sample)
    guard(read(BASE),sample)
    print(key,'weekly',sample['used_percent'],'%',flush=True)
    return sample
def smoke():
    require(not STOP.exists(),'quota stop')
    heartbeat('baseline')
    r=execute('smoke',SMOKE,dict(kind='smoke'))
    passed=r['ok'] and five(r['text']) and r['truncated'] is not True
    put(SM,dict(**r,five_tag=five(r['text']),passed=passed))
    require(passed,'smoke failed, check audit/smoke_host.json')
    print('PASS',r['usage'],r['elapsed_ns']/1e9,'s')
if __name__=='__main__':
    try:
        with exclusive():smoke()
    except Exception as exc:
        print('STOP',exc,file=sys.stderr);sys.exit(1)
