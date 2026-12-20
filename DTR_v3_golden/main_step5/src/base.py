from pathlib import Path
import os, json, hashlib, re, datetime, time, secrets
from decimal import Decimal as D
ROOT=Path(__file__).resolve().parents[1]
V3=ROOT.parent
V2=V3.parent/'DTR_v2_lean_step5'
DATA=ROOT/'data'
AUDIT=ROOT/'audit'
LOG=ROOT/'logs'
EV=ROOT/'evidence'
def canonical(x):return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False)
def sha(x):return hashlib.sha256((x if isinstance(x,str) else canonical(x)).encode()).hexdigest()
def fhash(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def put(p,data,*,locked=False):
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
    s=canonical(data)+'\n'
    if locked and p.exists():
        require(p.read_text()==s,'immutable record '+p.name);return
    t=p.with_suffix(p.suffix+'.'+secrets.token_hex(5)+'.tmp')
    with t.open('x') as f:f.write(s);f.flush();os.fsync(f.fileno())
    t.chmod(0o400 if locked else 0o600)
    if locked:os.link(t,p);t.unlink()
    else:os.replace(t,p)
def read(p):return json.loads(Path(p).read_text())
def append(p,x):
    with Path(p).open('a') as f:f.write(canonical(x)+'\n');f.flush();os.fsync(f.fileno())
def rows(p):return [json.loads(s) for s in Path(p).read_text().splitlines() if s]
def utctime():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='milliseconds')
def require(b,msg):
    if not b:raise ValueError(msg)
