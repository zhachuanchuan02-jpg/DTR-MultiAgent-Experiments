from pilot import *
from verifier import Worker
import subprocess
ids='F4668 F3418 F5337 F1786 F5001'.split()
old=ROOT.parent/'DTR_v6_transplant_ds_thinking50/main50'
out=ROOT/'probe5'
qs={q['id']:q for q in load_pool() if q['id'] in ids}
def pressure():
    s=subprocess.check_output(['/usr/bin/memory_pressure','-Q'],text=True,env={'PATH':'/usr/bin:/bin'})
    return int(re.search(r'(\d+)%',s)[1])
def main():
    assert list(qs)==ids
    assert PARAM==read(old/'plan.json')['params']
    for k,q in qs.items():
        prev=[]
        for r in (1,2):
            f=old/k/'prefix'
            for i in SEATS:validate(f,q,'prefix',r,i,prev,None,[])
            prev=read(f/f'r{r}.json')['items']
    PARAM.update(max_tokens=65536)
    assert PARAM==read(ROOT/'selected.json')
    if not (out/'start.json').exists():pin(out/'start.json',time.time())
    for r in (1,2):
        jobs=[]
        for k,q in qs.items():
            f=out/k/'prefix'
            prev=[] if r==1 else read(f/'r1.json')['items']
            for i in SEATS:
                data,*args=request_data(q,'prefix',r,i,prev,None,[])
                pin(f/f'r{r}s{i}.input',data)
                jobs.append((f/f'r{r}s{i}.reply',data['prompt'],q,i,args))
        def fetch(job):
            p,t,q,i,_=job
            x=call(p,t)
            print(now(),q['id'],p.stem,x['finish'],x['usage']['completion_tokens'],round(x['seconds']))
        with ThreadPoolExecutor(4) as net:list(net.map(fetch,jobs))
        if all((out/k/'prefix'/f'r{r}.json').exists() for k in ids):continue
        while pressure()<25:time.sleep(120)
        print(now(),'checking',r,pressure())
        with Worker() as w:
            for k,q in qs.items():
                f=out/k/'prefix'
                path=f/f'r{r}.json'
                if path.exists():continue
                items=[]
                for p,t,target,i,args in jobs:
                    if target==q:
                        items.append(solve_and_card(w,q,r,i,read(p),*args))
                chain=[] if r==1 else [read(f/'r1.json')['items']]
                put(path,dict(parent=sha(chain[0] if chain else None),items=items))
                chain.append(items)
                if r==2:pin(f/'snapshot.json',dict(notes=notes(chain),history=sha(chain),solved=any(e['verified'] for e,_,_ in sum(chain,[]))))
                print(now(),k,r,'wins',sum(e['verified'] for e,_,_ in items))
    if not (out/'end.json').exists():pin(out/'end.json',time.time())
if __name__=='__main__':
    with exclusive():main()
