from protocol import *
import api_probe as api
from concurrent.futures import ThreadPoolExecutor
def trial(x):
    n,q=x
    path=Path(f'split/{n}.json')
    if path.exists():return
    msg=fixed_request(q,1,n%4+1,blank(),[],[],OPTIONS)[0]
    opt=dict(max_tokens=4096,temperature=0.2,thinking={'type':'disabled'})
    t=time.time()
    s,e,b=api.call(msg,**opt)
    if e:api.stop(s,e)
    c=b['choices'][0]
    path.write_text(canonical(dict(params=opt,question=q['id'],usage=b['usage'],seconds=time.time()-t,finish=c['finish_reason'],text=c['message'].get('content'))))
    print(n,b['usage']['completion_tokens'],c['finish_reason'],round(time.time()-t),flush=True)
Path('split').mkdir(exist_ok=True)
with ThreadPoolExecutor(6) as ex:list(ex.map(trial,enumerate(map(json.loads,open('pool/cal.jsonl')))))
