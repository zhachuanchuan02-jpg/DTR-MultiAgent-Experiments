"""The only real subprocess boundary for model calls. Never reached by import or offline commands."""
from common import *
import concurrent.futures as cf
import subprocess
import platform

def managed():
    return any(os.getenv(k) is not None for k in ('CODEX_THREAD_ID','CODEX_SANDBOX','CODEX_SANDBOX_NETWORK_DISABLED',
        'CODEX_INTERNAL_ORIGINATOR_OVERRIDE','CODEX_MANAGED','CODEX_SESSION_ID','CODEX_CI','CODEX_CLI',
        'DTR_OFFLINE_TEST','OPENAI_CODEX','CODEX_SHELL','CODEX_RUN_ID','CODEX_TASK_ID','CODEX_AGENT_ID'))

def authorize(args):
    require(getattr(args,'live',False) and not getattr(args,'dry_run',False) and args.mode in LIMITS and
            not managed() and sys.stdin.isatty(),'requires an independent interactive host zsh')
    parent=subprocess.check_output(['/bin/ps','-p',str(os.getppid()),'-o','comm='],text=True).strip()
    require(Path(parent.lstrip('-')).name=='zsh','ordinary parent zsh required')
    empty()

def thread_reading(stream,tid,t0,t1,key):
    matched=False
    latest=None
    for line in stream:
        if b'"session_meta"' in line:
            ev=strict_load(line)
            if ev.get('type')=='session_meta':
                require(ev.get('payload',{}).get('id')==tid,'thread metadata mismatch')
                matched=True
        if b'"token_count"' not in line or b'"rate_limits"' not in line:continue
        obj=strict_load(line)
        payload=obj.get('payload',{})
        data=payload.get('rate_limits') or {}
        if payload.get('type')!='token_count' or data.get('limit_id') not in (None,'codex'):continue
        stamp=timestamp(obj['timestamp'])
        if not t0-0.002<=stamp<=t1+0.002:continue
        weekly=[];short=[]
        for name in ('primary','secondary'):
            v=data.get(name)
            if not isinstance(v,dict):continue
            clean={k:v.get(k) for k in ('window_minutes','used_percent','resets_at')}
            (weekly if v.get('window_minutes')==10080 else short).append(clean)
        if len(weekly)==1 and (latest is None or stamp>=timestamp(latest['utc'])):
            latest=dict(key=key,thread=tid,utc=iso(stamp),china=iso(stamp,CN),short=short,**weekly[0])
    return latest if matched else None

def session_sample(rc):
    """Read only the just-completed quota thread, only its rate-limit events."""
    require(not managed(),'host only')
    tid=rc['thread']
    require(re.fullmatch(r'[0-9a-fA-F]{8}-(?:[0-9a-fA-F]{4}-){3}[0-9a-fA-F]{12}',tid or ''),'heartbeat id')
    t0=timestamp(rc['started']);t1=timestamp(rc['ended'])
    session_root=Path(os.getenv('CODEX_HOME') or str(Path.home()/'.codex'))/'sessions'
    require(session_root.is_absolute() and session_root.resolve()==session_root,'unrecognized sessions path')
    days={dt.datetime.fromtimestamp(t,z).strftime('%Y/%m/%d') for z in (UTC,CN,None) for t in (t0,t1)}
    for attempt in range(2):
        matches=[]
        for day in days:
            folder=session_root/day
            require(folder.resolve()==folder,'session directory link')
            matches.extend(folder.glob('rollout-*-'+tid+'.jsonl'))
        require(len(matches)<=1,'ambiguous heartbeat thread')
        if matches:
            f=matches[0]
            require(f.resolve()==f and f.is_file(),'heartbeat link')
            with f.open('rb') as stream:
                latest=thread_reading(stream,tid,t0,t1,rc['key'])
            if latest is not None:return latest
        if not attempt:time.sleep(2)
    raise Budget('missing fresh weekly heartbeat')

class Host:
    virtual=False
    def __init__(self,args):
        authorize(args)
        self.args=args
        self.pool=cf.ThreadPoolExecutor(max_workers=16)
    def version(self):
        authorize(self.args)
        cmd=['codex','--version']
        cli=subprocess.check_output(cmd,cwd=BASE/'empty_cwd',text=True,timeout=30).strip()
        require(bool(re.fullmatch(r'[\w .+/-]{1,100}',cli)),'CLI version unavailable')
        return dict(cli=cli,model=MODEL,effort='low',python=platform.python_version(),os=platform.platform(),synthetic=False)
    def now(self):return time.time()
    def send(self,req):
        def launch():
            require(not managed() and self.args.live,'host context')
            empty()
            x=req['identity']
            ping=x['meta']['kind']=='heartbeat'
            require(x['argv']==argv(ping) and (not ping or x['prompt']==PING),'dispatch seal')
            stamp=time.time();start=time.monotonic_ns()
            try:
                r=subprocess.run(x['argv'],input=x['prompt'].encode(),capture_output=True,
                    cwd=BASE/'empty_cwd',start_new_session=True,timeout=180 if ping else 600,shell=False)
                a,b,code,to=r.stdout,r.stderr,r.returncode,False
            except subprocess.TimeoutExpired as err:
                a,b,code,to=err.stdout or b'',err.stderr or b'',124,True
            except OSError as err:
                a,b,code,to=b'',str(err).encode(),127,False
            return a,b,code,to,time.monotonic_ns()-start,time.time(),stamp
        return self.pool.submit(launch)
    def wait(self,futures,until):
        seconds=None if until is None else max(0,until-self.now())
        if futures:cf.wait(list(futures),timeout=seconds,return_when=cf.FIRST_COMPLETED)
        elif seconds:time.sleep(seconds)
    def sample(self,rc):
        require(self.args.live and not managed(),'host quota boundary')
        return session_sample(rc)
    def close(self):self.pool.shutdown(wait=True)
