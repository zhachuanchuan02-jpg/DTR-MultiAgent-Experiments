import os, json, hashlib, re, datetime
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def canonical(x): return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False)
def sha(x): return hashlib.sha256((x if isinstance(x,str) else canonical(x)).encode()).hexdigest()
def fhash(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def put(p,data,*,locked=False):
    p=Path(p);p.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
    s=canonical(data)+'\n'
    if locked and p.exists():
        if p.read_text()!=s: raise RuntimeError('cannot alter locked artifact '+p.name)
        return
    tmp=p.with_suffix(p.suffix+f'.{os.getpid()}.tmp')
    with tmp.open('w') as f: f.write(s); f.flush();os.fsync(f.fileno())
    tmp.chmod(0o400 if locked else 0o600)
    tmp.replace(p)
def read(p): return json.loads(Path(p).read_text())
def append(p,x):
    p=Path(p);p.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
    with p.open('a') as f: f.write(canonical(x)+'\n');f.flush();os.fsync(f.fileno())
def rows(p): return [json.loads(s) for s in Path(p).read_text().splitlines() if s]
def utctime(): return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='milliseconds')
def require(b,msg):
    if not b: raise ValueError(msg)
