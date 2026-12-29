import json, pathlib, shlex, time, http.client, urllib.parse, re, sys
MODEL='deepseek/deepseek-v4.1-flash-1214'
report=pathlib.Path('/tmp/dtr_v5_phase1_probe_report.md')
def config():
    d={}
    for line in pathlib.Path('/Users/chen/.config/dtr_v5_ds/api.env').read_text().splitlines():
        for item in shlex.split(line,comments=True):
            if '=' in item:
                k,v=item.split('=',1)
                d[k]=v
    return d
def call(messages,**kw):
    d=config()
    key=d['DS_API_KEY']
    u=urllib.parse.urlsplit(d['DS_API_BASE'])
    if not key or d['DS_MODEL']!=MODEL or u.scheme!='https' or u.username or u.query:
        return None,'configuration mismatch',{}
    c=http.client.HTTPSConnection(u.hostname,u.port,timeout=180)
    try:
        c.request('POST',u.path.rstrip('/')+'/chat/completions',json.dumps(dict(model=MODEL,messages=messages,**kw)),{'Content-Type':'application/json','Authorization':'Bearer '+key})
        r=c.getresponse()
        raw=r.read().decode(errors='replace').replace(key,'[redacted]')
        raw=re.sub(r'(?i)(?:sk-|bearer )[^"\s,]+','[redacted]',raw)
        try: data=json.loads(raw)
        except ValueError: data={}
        if r.status!=200 or not data.get('choices'):
            return r.status,str(data.get('error',raw))[:1000].replace(key,'[redacted]'),{}
        return r.status,'',data
    except Exception as ex:
        return None,type(ex).__name__+' '+str(ex).replace(key,'[redacted]'),{}
    finally: c.close()
def stop(status,error):
    msg=f'# DTR v5 Phase 1 探活停止\n\n{MODEL} · POST /chat/completions\n\nHTTP {status if status else "未收到响应"}\n\n```\n{error}\n```\n\n已停止。未完成校准及难度探针，Phase 2 未就绪，不建议启动。\n'
    report.write_text(msg)
    print(msg)
    sys.exit(1)
if __name__=='__main__':
    s,e,b=call([dict(role='user',content='Reply only OK')],max_tokens=128,temperature=0.2)
    if e: stop(s,e)
    print(s,b.get('model'),b.get('usage'),b['choices'][0]['finish_reason'],list(b['choices'][0]['message']))
    pathlib.Path('live.json').write_text(json.dumps(b))
