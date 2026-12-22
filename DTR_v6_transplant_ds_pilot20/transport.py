from core import *
import http.client,urllib.parse,shlex,ssl
MODEL='deepseek/deepseek-v4.1-flash-1214'
PARAM=dict(model=MODEL,max_tokens=4096,temperature=0.2,thinking={'type':'disabled'})
def call(path,text):
    payload=canonical(dict(messages=[dict(role='user',content=text)],**PARAM))
    if path.exists():
        x=read(path)
        require(x['request_sha']==sha(payload),'request drift')
        return x
    d={}
    for line in Path('/Users/chen/.config/dtr_v5_ds/api.env').read_text().splitlines():
        for item in shlex.split(line,comments=True):
            if '=' in item:
                k,v=item.split('=',1)
                d[k]=v
    u=urllib.parse.urlsplit(d['DS_API_BASE'])
    secret=d.pop('DS_API_KEY')
    require(secret and d['DS_MODEL']==MODEL and u.scheme=='https' and not (u.username or u.query or u.fragment),'configuration')
    require(secret not in payload,'redaction')
    for j in range(3):
        stamp=path.with_suffix('.try'+str(j))
        if stamp.exists():
            require(read(stamp)['retryable'],'permanent API failure')
            continue
        if j:time.sleep(3**j)
        c=http.client.HTTPSConnection(u.hostname,u.port,timeout=180)
        status='network'
        retry=True
        start=time.time()
        try:
            c.request('POST',u.path.rstrip('/')+'/chat/completions',payload.encode(),{'Content-Type':'application/json','Authorization':'Bearer '+secret})
            r=c.getresponse()
            status=r.status
            raw=r.read()
            retry=status in [408,429,500,502,503,504]
            if status==200:
                b=json.loads(raw)
                v=b['choices'][0]
                x=dict(content=v['message']['content'] or '',finish=v['finish_reason'],usage={k:int(b['usage'][k]) for k in ('prompt_tokens','completion_tokens','total_tokens')},request_sha=sha(payload),seconds=time.time()-start,attempt=j+1)
                require(secret not in canonical(x),'redaction')
                put(path,x)
                return x
        except (OSError,http.client.HTTPException):
            status='network'
            retry=True
        except Exception:
            status='invalid'
            retry=False
        finally:c.close()
        put(stamp,dict(status=status,retryable=retry,seconds=time.time()-start))
        print(path.stem,status,'attempt',j+1,flush=True)
        if not retry:break
    raise RuntimeError('API stopped '+str(status))
