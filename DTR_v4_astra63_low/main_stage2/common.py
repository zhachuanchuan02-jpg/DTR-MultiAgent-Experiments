"""Common wire format, pinned paths and durable append-only storage (Python 3.9+)."""
import argparse, contextlib, datetime as dt, fcntl, hashlib, json, math, os, re
import stat, sys, tempfile, time
from pathlib import Path

sys.dont_write_bytecode = True
os.umask(0o077)
BASE = Path('/Users/chen/cc随手做/DTR_v4_astra63_low/main_stage2')
if Path(__file__).absolute().parent != BASE or BASE.resolve() != BASE:
    raise RuntimeError('stage2 must be the original real directory')
ROOT = BASE.parent
VERSION = 'DTR-v4-B-main-v1'
POOL = 'd9c07bb4a6b037ea81506fa139489d7787f08277a4b5002637e35b030a8e1fd9'
HANDOFF = '50f3a99e401db641dada35c25ae29d1177f73b71507ea4780f5b860f3f20223f'
DOM = ('alg','num','dis','fun')
SOURCES = ('PutnamBench','miniF2F Test','FormalMATH')
CROSS = ((9,8,13),(11,7,12),(18,6,6),(13,7,10))
SEATS = (1,2,3,4)
PAIRS = ('12','13','14','23','24','34')
ARMS = tuple(c+str(k) for c in ('on','off') for k in range(5))
OPTIONS = dict(effort='low',format=3)
MODEL = 'gpt-6.3-astra'
FLAGS = 'shell_tool unified_exec unified_exec_tty shell_snapshot apps plugins multi_agent computer_use image_generation hooks memories'.split()
BAN = 'Do not call tools, shell, MCP, commands, files, search, network or Lean. Respond directly in plain text only.\n'
PING = 'Reply OK only.'
ORIGINAL_LIMITS = {'wave1':[35,60], 'wave2':[38,65], 'all':[70,80]}
EXPANSION_LIMITS = {'wave1':[42,68], 'wave2':[38,65], 'all':[70,80]}
WAVE1_LIMITS = {'wave1':[43,68], 'wave2':[38,65], 'all':[70,80]}
LIMITS = dict(WAVE1_LIMITS,wave2=[50,65])
OLD_WAVE2 = [98,98]  # Absolute ceiling dominates for every nonnegative baseline.
PREVIOUS_RESET = 1797896425
FIELDS = ('input_tokens','cached_input_tokens','output_tokens','reasoning_output_tokens','total_tokens','uncached_input_tokens')
UTC = dt.timezone.utc
CN = dt.timezone(dt.timedelta(hours=8))

def argv(ping=False):
    cmd = ['codex','exec','-m',MODEL,'-c','model_reasoning_effort="low"']
    if not ping:
        cmd += ['--ephemeral']
    for flag in FLAGS:
        cmd += ['--disable',flag]
    return cmd+['-c','web_search="disabled"','--ignore-user-config','--ignore-rules','--skip-git-repo-check','--json','-s','read-only','-C',str(BASE/'empty_cwd'),'-']

class Block(ValueError):
    code = 3

class Budget(Block):
    code = 2

class Amendment(Block):
    code = 4

class Parser(argparse.ArgumentParser):
    def error(self, message):
        raise Block('参数错误 '+message)

def command(fn):
    try:
        return fn() or 0
    except (Block,ValueError,FileNotFoundError,PermissionError,BlockingIOError) as exc:
        print('STOP', str(exc)[:420], file=sys.stderr)
        return getattr(exc,'code',3)
    except KeyboardInterrupt:
        return 3

def require(test, why, exc=Block):
    if not test:
        raise exc(why)

def canonical(obj):
    return json.dumps(obj,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False)

def sha(x):
    data = x if isinstance(x,bytes) else (x if isinstance(x,str) else canonical(x)).encode()
    return hashlib.sha256(data).hexdigest()

def H(tag,*args):
    return sha([VERSION,POOL,tag,*args])

def strict_load(s):
    def obj(items):
        d = dict(items)
        require(len(d)==len(items),'duplicate JSON key')
        return d
    def bad(_):
        raise Block('non-finite JSON')
    return json.loads(s,object_pairs_hook=obj,parse_constant=bad)

def read(p):
    return strict_load(p.read_bytes())

def fhash(p):
    require(p.is_file() and not p.is_symlink() and p.resolve()==p,'unexpected file '+str(p))
    return sha(p.read_bytes())

def iso(t=None,zone=UTC):
    return dt.datetime.fromtimestamp(time.time() if t is None else t,zone).isoformat(timespec='microseconds')

def timestamp(s):
    # macOS Python 3.9 accepts only three or six fractional digits.
    s=re.sub(r'\.(\d+)(?=Z|[+-]\d{2}:\d{2}$)',lambda m:'.'+(m[1]+'000000')[:6],s)
    t=dt.datetime.fromisoformat(s.replace('Z','+00:00'))
    require(t.tzinfo is not None,'naive time')
    return t.timestamp()

def digits(n):
    return type(n) in (int,float) and math.isfinite(n)

def pathsafe(p):
    require(p.is_absolute() and (BASE in p.parents or p==BASE) and '..' not in p.parts and p.resolve()==p,'unsafe path '+str(p))
    if p.exists() and not p.is_dir():
        info=p.lstat()
        require(stat.S_ISREG(info.st_mode) and info.st_nlink==1,'not an unlinked regular file '+p.name)
    return p

def empty():
    p=pathsafe(BASE/'empty_cwd')
    require(p.is_dir() and not list(p.iterdir()),'empty_cwd changed')

def private_runtime():
    for p in [BASE/'lean_env/home',BASE/'lean_env/tmp']:
        require(pathsafe(p).is_dir(),'runtime directory absent')
    os.environ['TMPDIR']=str(BASE/'lean_env/tmp')
    tempfile.tempdir=str(BASE/'lean_env/tmp')

def inventory(root=BASE):
    pathsafe(root)
    for folder,dirs,files in os.walk(root,followlinks=False):
        for name in dirs+files:
            p=Path(folder)/name
            st=p.lstat()
            if name=='.DS_Store' and stat.S_ISREG(st.st_mode) and st.st_nlink==1:
                continue  # Finder metadata is not an experiment log. empty() remains strict.
            require((stat.S_ISDIR(st.st_mode) or (stat.S_ISREG(st.st_mode) and st.st_nlink==1))
                    and not st.st_mode&0o077,'unsafe entry '+str(p.relative_to(root)))
    empty()

class Store:
    """No mutable state is authoritative. The live store fsyncs file and parent."""
    def __init__(self,root=BASE,synthetic=False):
        self.root=pathsafe(root)
        self.synthetic=synthetic
        require((synthetic and BASE/'tests' in root.parents and root!=BASE) or
                (not synthetic and root==BASE),'store boundary')
        require(root.is_dir(),'missing store')
    def path(self,rel):
        p=self.root/rel
        require(self.root in p.parents and not Path(rel).is_absolute() and '..' not in Path(rel).parts,'bad path '+str(rel))
        if self.synthetic:
            # Temporary fixture tree is private to the test process.
            require(not p.is_symlink(),'fixture link')
            return p
        return pathsafe(p)
    def has(self,k):
        return self.path(k).is_file()
    def get(self,k):
        p=self.path(k)
        try:
            return read(p)
        except (ValueError,OSError) as e:
            raise Block('cannot read '+str(k)) from e
    def raw(self,k):
        return self.path(k).read_bytes()
    def files(self,pattern):
        return sorted(str(p.relative_to(self.root)) for p in self.root.glob(pattern) if p.is_file() and p.name!='.DS_Store')
    def sync(self,p):
        if not self.synthetic:
            fd=os.open(str(p),os.O_RDONLY)
            try: os.fsync(fd)
            finally: os.close(fd)
    def directory(self,k,exclusive=False):
        p=self.path(k)
        if exclusive or not p.exists():
            p.mkdir(mode=0o700,parents=True,exist_ok=not exclusive)
            self.sync(p.parent)
        require(p.is_dir() and not p.is_symlink(),'not a directory '+str(k))
        return p
    def write(self,k,data,replace=False):
        p=self.path(k)
        raw=data if isinstance(data,bytes) else data.encode()
        if p.exists() and not replace:
            require(p.read_bytes()==raw,'immutable record changed '+str(k))
            return
        if not p.parent.exists():
            self.directory(p.parent.relative_to(self.root))
        with tempfile.NamedTemporaryFile(dir=p.parent,prefix='.pending-',delete=False) as fh:
            fh.write(raw)
            fh.flush()
            if not self.synthetic:
                os.fsync(fh.fileno())
        if not replace:
            require(not p.exists(),'concurrent creation '+str(k))
        os.replace(fh.name,p)
        self.sync(p.parent)
    def put(self,k,obj,replace=False):
        self.write(k,canonical(obj)+'\n',replace)
    @contextlib.contextmanager
    def lock(self):
        fd=os.open(str(self.root),os.O_RDONLY)
        try:
            fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
            inventory(self.root)
            private_runtime()
            yield
        finally:
            os.close(fd)

def check_sha(obj,label):
    require(isinstance(obj,dict) and set(obj)=={'body','sha'} and sha(obj['body'])==obj['sha'],'broken seal '+label)
    return obj['body']

def sealed(x):
    return dict(body=x,sha=sha(x))

def key(q,kind,arm,r,i):
    return f'{q}-{kind}-{arm}-r{r}-s{i}'

def rid(q,kind,arm,r):
    return f'{q}-{kind}-{arm}-r{r}'

def logic(k):
    return VERSION+'/'+k.replace('-','/')

def plan_id(p):
    # Identity of existing requests is the immutable A, also after queue extension.
    return p['origin_plan'] if 'origin_plan' in p else sha(p)

def brief(q):
    return {k:q[k] for k in ('id','domain','decl_sha','type_hash')}

def ratio(n,d):
    return n/d if d else None
