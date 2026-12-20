from protocol import *
import api_probe as api
from concurrent.futures import ThreadPoolExecutor
def trial(x):
    n,q=x
    path=Path(f'tune/{n}.json')
    if path.exists():return
    msg=request(q,'prefix','prefix',1,1,*start(q,'prefix','prefix',None,None),None,None)[0]
    opt=dict(max_tokens=3072,temperature=0.2,**[dict(thinking=dict(type='enabled',budget_tokens=1024)),dict(reasoning_effort='minimal'),dict(reasoning=dict(max_tokens=1024))][n//3])
    t=time.time()
    s,e,b=api.call([dict(role='user',content=msg)],**opt)
    if e:
        if s in [400,422]:print(n,s,e);return
        api.stop(s,e)
    c=b['choices'][0]
    path.write_text(canonical(dict(params=opt,question=q['id'],usage=b['usage'],seconds=time.time()-t,finish=c['finish_reason'],text=c['message'].get('content'))))
    print(n,b['usage']['completion_tokens'],c['finish_reason'],round(time.time()-t),flush=True)
Path('tune').mkdir(exist_ok=True)
with ThreadPoolExecutor(6) as ex:list(ex.map(trial,enumerate(list(map(json.loads,open('pool/cal.jsonl')))[:3]*3)))
