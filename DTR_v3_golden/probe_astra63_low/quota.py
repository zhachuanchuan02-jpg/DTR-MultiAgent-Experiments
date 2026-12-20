from pathlib import Path
import json,datetime as dt,sys
def latest():
    root=Path.home()/'.codex/sessions'
    paths=sorted((p for p in root.glob('*/*/*/*.jsonl') if not p.is_symlink()),key=lambda p:p.stat().st_mtime,reverse=True)
    best=None
    for p in paths[:40]:
        if best and p.stat().st_mtime+2 < best[0]: break
        with p.open('rb') as f:
            end=f.seek(0,2)
            while end>0:
                start=max(0,end-65536)
                f.seek(start)
                b=f.read(end-start)
                if start and b'\n' in b: 
                    i=b.index(b'\n')+1
                    b=b[i:];start+=i
                end=start
                for line in reversed(b.splitlines()):
                    if b'"rate_limits":' not in line or b'"token_count"' not in line: continue
                    try: e=json.loads(line)
                    except ValueError: continue
                    a=e.get('payload',{})
                    r=a.get('rate_limits') or {}
                    if a.get('type')!='token_count' or r.get('limit_id') not in (None,'codex'):continue
                    d={k:{i:r[k].get(i) for i in ['used_percent','window_minutes','resets_at']} for k in ['primary','secondary'] if isinstance(r.get(k),dict)}
                    if not d:continue
                    t=dt.datetime.fromisoformat(e['timestamp'].replace('Z','+00:00')).timestamp()
                    if not best or t>best[0]:best=(t,dict(timestamp=e['timestamp'],**d))
                    end=0;break
    return dict(observed_at=dt.datetime.now(dt.timezone.utc).isoformat(),**(best[1] if best else {}))
if __name__=='__main__':
    s=latest()
    with open('audit/'+sys.argv[1]+'.json','x') as f:json.dump(s,f,indent=2)
    print(s)
