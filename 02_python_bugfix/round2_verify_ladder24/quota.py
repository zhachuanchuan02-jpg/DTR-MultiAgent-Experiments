import json,time
from datetime import datetime
from pathlib import Path

WINDOW=21600

def enforce(start,used,now=None):
    elapsed=(time.time() if now is None else now)-start
    if not 0<=elapsed<WINDOW or type(used) not in (int,float) or not 0<=used<85:
        raise RuntimeError('quota unavailable, >=85%, or 21600s window expired')

def meter(root=None,now=None):
    root=root or Path.home()/'.codex/sessions'
    now=time.time() if now is None else now
    latest=now-WINDOW
    value=None
    paths=sorted(((p.stat().st_mtime,p) for p in root.glob('*/*/*/*.jsonl')),reverse=True)
    for modified,path in paths:
        if modified<latest:break
        with path.open('rb') as stream:
            for line in stream:
                if b'"rate_limits"' not in line:continue
                try:event=json.loads(line)
                except ValueError:continue  # partial append
                payload=event.get('payload',{})
                if event.get('type')!='event_msg' or payload.get('type')!='token_count':continue
                limits=payload.get('rate_limits')
                if not limits or limits.get('limit_id') not in (None,'codex'):continue
                stamp=datetime.fromisoformat(event['timestamp'].replace('Z','+00:00')).timestamp()
                if stamp<latest or not 0<=now-stamp<WINDOW:continue
                readings=[limits[k]['used_percent'] for k in ('primary','secondary') if limits.get(k)]
                if not limits.get('primary') or any(type(x) not in (int,float) or not 0<=x<=100 for x in readings):
                    raise RuntimeError('invalid Codex quota')
                value=max(readings+[value] if stamp==latest and value is not None else readings)
                latest=stamp
    if value is None:raise RuntimeError('missing or stale Codex session quota')
    return value
