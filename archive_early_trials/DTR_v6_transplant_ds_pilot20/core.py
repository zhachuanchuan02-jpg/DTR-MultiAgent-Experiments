"""Isolated host utilities. Python >= 3.9."""
import os,sys,json,hashlib,datetime,time,re,tempfile,fcntl
from pathlib import Path
from contextlib import contextmanager

ROOT=Path(__file__).resolve().parent
AUDIT=ROOT/'audit'
DATA=ROOT/'host'
WORK=ROOT/'empty_cwd'
os.umask(0o077)
def require(cond,message):
    if not cond: raise ValueError(message)
def canonical(x):
    return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False)
def sha(x):
    return hashlib.sha256((x if isinstance(x,str) else canonical(x)).encode('utf-8')).hexdigest()
def fhash(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text(encoding='utf-8'))
def write(p,s):
    require(ROOT in p.resolve().parents,'path outside sandbox')
    p.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile('w',encoding='utf-8',dir=p.parent,delete=False) as f:
        f.write(s);f.flush();os.fsync(f.fileno())
    os.replace(f.name,p)
def put(p,x):write(p,canonical(x)+'\n')
def pin(p,x):
    if p.exists():require(read(p)==x,'record changed: '+p.name)
    else:put(p,x)
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
@contextmanager
def exclusive():
    for p in (WORK,AUDIT,DATA):
        require(p.resolve()==p,'unsafe link')
        p.mkdir(exist_ok=True)
    require(not list(WORK.iterdir()),'empty_cwd is not empty')
    with (ROOT/'.host.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        yield
