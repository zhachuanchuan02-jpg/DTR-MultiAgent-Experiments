from api_probe import *
from concurrent.futures import ThreadPoolExecutor
def test(pair):
    i,opt=pair
    t=time.time()
    s,e,b=call([dict(role='user',content='Compute 123*47. Give only the number.')],**opt)
    row=dict(status=s,error=e,params=opt,seconds=time.time()-t,usage=b.get('usage'),finish=b['choices'][0]['finish_reason'] if b else None)
    print(row,flush=True)
    pathlib.Path(f'check{i}.json').write_text(json.dumps(row))
    if e and s not in (400,422):stop(s,e)
with ThreadPoolExecutor(4) as ex:
    list(ex.map(test,enumerate([dict(max_tokens=128,temperature=0.2,reasoning_effort='low'),dict(max_tokens=128,temperature=0.2,thinking={'type':'disabled'}),dict(max_tokens=8,temperature=0),dict(max_tokens=128,temperature=0.2,thinking={'type':'enabled'})])))
