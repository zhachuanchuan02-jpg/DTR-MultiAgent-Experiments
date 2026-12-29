"""Only validate the locked, statement-only inputs. No model calls or prompt templates."""
from pathlib import Path
from hashlib import sha256
import json
ROOT=Path(__file__).resolve().parents[1]
N={'probe10':10,'probe6':6,'stage2_pool':320,'stage3_heldout':80}
def plain(q):
 if type(q)!=dict or set(q)!={'binders','goal','opens'} or any(type(v)!=str for v in q.values()) or not q['goal'].strip():
  raise ValueError('malformed solver row')
 return q
def read_locked(name):
 if name not in N:raise ValueError('unknown input')
 p=ROOT/'solver'/(name+'.jsonl')
 lock=json.loads((ROOT/'pool/lock.json').read_text())
 raw=p.read_bytes()
 if sha256(raw).hexdigest()!=lock['sha256']['solver/'+p.name]:raise ValueError('checksum')
 items=[plain(json.loads(s)) for s in raw.decode('utf-8').splitlines()]
 if len(items)!=N[name]:raise ValueError('incomplete input')
 return items
if __name__=='__main__':
 for name in N:print(name,len(read_locked(name)),'structural checks only')
