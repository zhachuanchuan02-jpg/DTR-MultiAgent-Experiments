from core import *
import subprocess, threading

PARAM=dict(model='gpt-6.3-astra', reasoning_effort='low', backend='codex_exec')
STOP=threading.Event()
STOP_LOCK=threading.Lock()
STOP_REASON=''
TRANSIENT=re.compile(r'\b(429|500|502|503|504)\b|timeout|timed out|connection reset|temporarily unavailable|stream disconnected|error sending request|connection closed|broken pipe|unexpected eof|tls|dns|network|rate limit|overloaded|reconnecting',re.I)
# Emit only known diagnostics, never raw CLI output or command arguments.
DIAGNOSTIC=re.compile(TRANSIENT.pattern+r'|operation not permitted|not logged in|login required|usage limit|quota exceeded|unauthorized|invalid_api_key|permission denied|not supported|unexpected argument|connection refused|certificate verify failed',re.I)

def halt(stem,exc):
    global STOP_REASON
    with STOP_LOCK:
        if STOP.is_set():return
        tail=getattr(exc,'stderr',None) or ''
        if isinstance(tail,bytes):tail=tail.decode(errors='replace')
        safe=' '.join(m.group() for m in DIAGNOSTIC.finditer(tail[-200:]))[:200]
        msg=str(exc) if isinstance(exc,(RuntimeError,SystemExit,ValueError)) else getattr(exc,'strerror',None)
        STOP_REASON=f'{stem} {type(exc).__name__}: {msg or "transport failure"} stderr={safe or "-"}'
        STOP.set()
        print(STOP_REASON,flush=True)

def quota_guard(root=None):
    root=root or Path.home()/'.codex/sessions/2026'
    files=sorted((p for p in root.rglob('*.jsonl') if not p.is_symlink() and p.is_file()),key=lambda p:p.stat().st_mtime_ns,reverse=True)
    for p in files:
        last=None
        with p.open('rb') as stream:
            for line in stream:
                if b'"token_count"' not in line or b'"rate_limits"' not in line:continue
                try:data=json.loads(line)
                except ValueError:continue
                limits=(data.get('payload') or {}).get('rate_limits') or {}
                primary=limits.get('primary') or {}
                if primary.get('used_percent') is not None:last=primary
        if last:
            used=float(last['used_percent'])
            require(0<=used<=100,'invalid quota')
            if used>=90:
                exc=SystemExit(f'STOP codex quota guard triggered: used_percent={used}')
                halt(p.stem,exc)
                raise exc
            require(last.get('window_minutes',10080)==10080,'primary quota is not 7d')
            return used
    raise SystemExit('STOP missing codex quota telemetry')

CMD=['/opt/homebrew/bin/codex','exec','--ignore-user-config','--ignore-rules','-c','skills.bundled.enabled=false','-c','features.shell_snapshot=false','-c','features.memories=false',
     '-c','log_dir='+json.dumps(str(AUDIT)), '-c','sqlite_home='+json.dumps(str(DATA)),
     '-m',PARAM['model'],'-c','model_reasoning_effort=low','-c','approval_policy=never',
     '--sandbox','read-only','--skip-git-repo-check','--ephemeral','--json',
     '-c','project_doc_max_bytes=0','-c','web_search="disabled"',
     '-c','features.shell_tool=false','-c','features.multi_agent=false',
     '-c','developer_instructions="Pure text completion only. Never invoke tools, access files or execute commands. Return only the requested text."','-']

def invoke(text):
    proc=subprocess.run(CMD,input=text,capture_output=True,text=True,cwd=WORK,
                        env=dict(CODEX_SQLITE_HOME=str(DATA), **{k:os.environ[k] for k in ('HOME','PATH','LANG','TMPDIR') if k in os.environ}),timeout=240)
    try:return parse_response(proc)
    except Exception as exc:
        exc.stderr=proc.stderr
        raise

def parse_response(proc):
    err=(proc.stderr+' '+proc.stdout).lower()
    if proc.returncode and (match:=TRANSIENT.search(err)):
        raise TimeoutError(match.group())
    answer=None
    usage=None
    failed=False
    for line in proc.stdout.splitlines():
        try:event=json.loads(line)
        except ValueError:continue
        kind=event.get('type')
        item=event.get('item',{})
        if item.get('type')=='error' and (match:=TRANSIENT.search(err)):
            raise TimeoutError(match.group())
        if kind in ('item.started','item.completed','item.updated'):
            require(item.get('type') in ('agent_message','reasoning'),'STOP unexpected tool event')
            if kind=='item.completed' and item['type']=='agent_message':answer=item['text']
        if kind=='turn.completed':usage=event.get('usage') or {}
        if kind=='turn.failed':failed=True
    if proc.returncode or failed or not answer or usage is None:
        if 'operation not permitted' in err and 'initialize' in err:
            raise RuntimeError('STOP Codex initialization denied by operating system')
        if re.search(r'not logged in|login required|usage limit|quota exceeded|unauthorized|invalid_api_key|permission denied|not supported|unexpected argument',err):
            raise RuntimeError('STOP permanent Codex failure (access, quota or parameters)')
        if TRANSIENT.search(err):
            raise TimeoutError(TRANSIENT.search(err).group())
        raise RuntimeError(f'STOP Codex failed or incomplete turn (exit {proc.returncode})')
    # Older CLIs may omit usage. Never synthesize an answer on failure.
    x,y=(int(usage.get(k,0)) for k in ('input_tokens','output_tokens'))
    return answer,dict(prompt_tokens=x,completion_tokens=y,total_tokens=x+y)

def call(path,text):
    path=Path(path)
    digest=sha(canonical(dict(messages=[dict(role='user',content=text)],**PARAM)))
    if path.exists():
        obj=read(path)
        require(obj['request_sha']==digest,'request drift')
        return obj
    require(path.parent.resolve()==Path('/tmp').resolve() or ROOT in path.resolve().parents,'unsafe output')
    require(WORK.resolve()==WORK and not any(WORK.iterdir()),'unsafe cwd')
    start=time.time()
    try:
        for attempt in range(1,6):
            if STOP.is_set():raise RuntimeError(f'STOP transport halted: {STOP_REASON}')
            try:
                content,usage=invoke(text)
                break
            except (TimeoutError,subprocess.TimeoutExpired) as exc:
                if attempt==5:
                    reason='timeout' if isinstance(exc,subprocess.TimeoutExpired) else str(exc)
                    failure=RuntimeError(f'STOP Codex retries exhausted: {reason or "timeout"}')
                    failure.stderr=getattr(exc,'stderr',None)
                    raise failure from None
                print(f'retry {path.stem} attempt {attempt+1}',flush=True)
                time.sleep(min(30,2**attempt))
        obj=dict(content=content,finish='stop',usage=usage,request_sha=digest,seconds=time.time()-start,attempt=attempt)
        if path.parent.resolve()==Path('/tmp').resolve():
            with path.open('x') as f:f.write(canonical(obj)+'\n')
        else:put(path,obj)
        return obj
    except Exception as exc:
        halt(path.stem,exc)
        raise
