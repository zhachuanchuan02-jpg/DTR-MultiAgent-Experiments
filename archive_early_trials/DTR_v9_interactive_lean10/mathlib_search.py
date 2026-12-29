"""Read-only Lean environment index. No declaration values are serialized."""
import functools
import itertools
import gzip
import json
import re
import subprocess
import tempfile
import time
from pathlib import Path

import pilot_v8_v2 as p
from core import put, sha, fhash, require

ROOT = p.ROOT
INDEX = ROOT/'mathlib.jsonl.gz'
META = ROOT/'mathlib_index.json'
CAP = 60_000_000
FORBIDDEN = re.compile(r"\b(?:axiom|sorry\w*|admit\w*)\b|⋯|…", re.I)


def norm(s):
    return re.sub(r'[\s()]', '', s)


def install(path, seconds):
    size = path.stat().st_size
    require(0 < size < CAP, 'index size')
    count = 0
    with gzip.open(path, 'rt') as f:
        for row in f:
            name, kind, ty, h = json.loads(row)
            require(kind in ('theorem','lemma','def','abbrev','structure') and h.isdigit(), 'invalid entry')
            count += 1
    require(count > 50000, 'incomplete Mathlib')
    info = dict(count=count, bytes=size, seconds=round(seconds, 3), sha256=fhash(path),
                source='Lean 4.33.1 Mathlib.olean', version=p.v.lean_version())
    path.replace(INDEX)
    put(META, info)
    rows.cache_clear()
    blocked.cache_clear()
    print(info)


def build():
    start = time.monotonic()
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        path = Path(tmp)/'index.gz'
        with subprocess.Popen([ROOT/'lean_env/runlean','--run',ROOT/'IndexMathlib.lean'],
                              stdout=subprocess.PIPE) as proc, gzip.open(path,'wb',compresslevel=3) as out:
            for line in proc.stdout:
                out.write(line)
            require(proc.wait() == 0, 'Lean export failed')
        install(path, time.monotonic()-start)


@functools.lru_cache(maxsize=1)
def rows():
    require(INDEX.stat().st_size < CAP and fhash(INDEX)==p.read(META)['sha256'], 'index drift')
    with gzip.open(INDEX, 'rt') as f:
        return [(n.lower(), n, k, t, h) for n,k,t,h in map(json.loads,f)]


@functools.lru_cache(maxsize=1)
def blocked():
    """Also withhold aliases appearing in the types of other declarations."""
    targets = [q for q,_,_ in itertools.islice(p.cohort(),10)]
    goals = {norm(q['goal']):q['id'] for q in targets}
    hashes = {str(q['type_hash']):q['id'] for q in targets}
    names = set()
    found = set()
    for key,n,k,t,h in rows():
        compact = norm(t)
        pid = hashes.get(h) or next((goals[g] for g in goals if g in compact),None)
        if pid:
            found.add(pid)
            names.add(key)
    require(len(found)==10,'target protection incomplete')
    return names


def allowed(n, kind, ty, h, q):
    sig = f'{kind} {n} : {ty}'
    goal = norm(q['goal'])
    if kind not in ('theorem','lemma','def','abbrev','structure'):
        return False
    if not goal or goal in norm(ty) or FORBIDDEN.search(sig):
        return False
    lower = sig.lower()
    if any(name in lower for name in blocked()):
        return False
    banned = {str(q.get(key,'')) for key in ('decl_sha','type_hash')}
    if str(h) in banned or n in banned or any(sha(x) in banned for x in
            (n, n.lower(), ty, norm(ty), sig, norm(sig), sig+' := by',
             f"theorem DtrGoal {q.get('binders','')} : {ty} := by")):
        return False
    return not any(p.t6.suspicious(s) for s in (n, n.split('.')[-1], ty, sig))


def search_mathlib(query, q, limit=10):
    words = query.lower().strip().split()
    limit = min(10, int(limit))
    if not words or len(query)>200 or len(words)>12 or limit<=0:
        return []
    hits = []
    for key,n,k,t,h in rows():
        names = all(w in key for w in words)
        if not names:
            text = key+' '+t.lower()
            if not all(w in text for w in words):
                continue
        rank = 0 if key==words[0] else 1 if key.endswith('.'+words[0]) else 2 if names else 3
        hits.append((rank,len(n),n,k,t,h))
    result = []
    for _,_,n,k,t,h in sorted(hits):
        if len(t)<=4000 and allowed(n,k,t,h,q):
            result.append(f'{k} {n} : {t}')
            if len(result)==limit:
                break
    return result


if __name__ == '__main__':
    build()
