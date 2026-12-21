from protocol import *
from verifier import LeanPool,lean_version
import api_probe as api
from concurrent.futures import ThreadPoolExecutor,wait
import threading
params=dict(max_tokens=4096,temperature=0.2,thinking=dict(type='disabled'))
halt=threading.Event()
def collect(future,label):
    while wait([future],timeout=60).not_done:
        print(label,'still waiting',flush=True)
    return future.result()
def generate(req):
    text,m,_,_=req
    k=key(m['question'],m['block'],m['arm'],m['round'],m['seat'])
    p=out/'calls'/(k+'.json')
    head=template(OPTIONS)
    require(text.startswith(BAN+head+'\n\n'),'prompt drift')
    messages=[dict(role='system',content=head),dict(role='user',content=text[len(BAN+head)+2:])]
    digest=sha([messages,params,api.MODEL])
    if p.exists():
        b=read(p);require(b['request_sha']==digest,'input drift');return b
    if halt.is_set():raise SystemExit(1)
    t=time.time()
    for attempt in range(3):
        s,e,data=api.call(messages,**params)
        if not e or s not in (None,408,429,500,502,503,504) or e=='configuration mismatch' or attempt==2:break
        print(k,'API retry',attempt+1,'HTTP',s,flush=True)
        if halt.wait(2**(attempt+1)):raise SystemExit(1)
    if e or data.get('model')!=api.MODEL:
        print(k,'API stopped HTTP',s,flush=True)
        halt.set()
        api.stop(s,e or 'unexpected model')
    c=data['choices'][0]
    b=dict(key=k,request_sha=digest,text=c['message'].get('content') or '',finish_reasons=[c['finish_reason']],usage=data['usage'],truncated=c['finish_reason']=='length',truncated_source='finish_reason',tool_count=0,elapsed_ns=int((time.time()-t)*1e9),started=t,params=params,model=data['model'],messages=messages,status=s)
    put(p,b)
    return b
def arm(q,block='prefix',a='prefix',slot=None,snapshot=None):
    path=out/'rounds'/f"{q['id']}-{block}-{a}"
    priv,c0,board,origin,clear=start(q,block,a,slot,snapshot)
    rounds=[];parent=origin
    for r in ([1,2] if block=='prefix' else [3,4,5]):
        p=path/f'{r}.json'
        if p.exists():
            row=check_sha(read(p),'round')
            require(row['parent']==parent and row['origin']==origin,'parent drift')
        else:
            t=time.time()
            print(path.name,'round',r,'start',flush=True)
            reqs=[request(q,block,a,r,i,priv,c0,board,origin,clear,parent,slot) for i in SEATS]
            calls=[net.submit(generate,req) for req in reqs]
            jobs=[lean.submit(process,q,req,collect(b,f'{path.name} r{r} API s{j+1}'),priv[j],board[j] if board else None) for j,(req,b) in enumerate(zip(reqs,calls))]
            items=[collect(job,f'{path.name} r{r} Lean s{index}') for index,job in enumerate(jobs,1)]
            row=join(q,block,a,r,parent,origin,items,time.time(),t,[])
            put(p,sealed(row))
            print(path.name,'round',r,'done',round(time.time()-t,1),'s',flush=True)
        rounds.append(row);priv=row['private'];board=row['board'];parent=sha(row)
    result=snap(q,rounds) if block=='prefix' else sealed(dict(solved=any(e['verified'] for x in rounds for e in x['events']),history=[sha(x) for x in rounds]))
    pin(out/'results'/(path.name+'.json'),result)
    print(path.name,result['body']['solved'],flush=True)
    return result
def probe(qs,teams):
    results=list(teams.map(arm,qs))
    lost=[(q,x) for q,x in zip(qs,results) if not x['body']['solved']]
    chosen=[]
    for src in SOURCES:
        g=[v for v in lost if v[0]['source']==src]
        if g:chosen.append(g[0])
    chosen.extend([v for v in lost if v not in chosen][:4-len(chosen)])
    for j,(q,x) in enumerate(chosen):
        arm(q,'primary','on0',dict(queues=['primary'],slot=j+1,masks=[[]]),x)
def loadqs(name):return list(map(json.loads,open(ROOT/'pool'/(name+'.jsonl'))))
if __name__=='__main__':
    mode=sys.argv[1]
    require(mode in ('probe','main'),'mode')
    out=ROOT/mode
    with exclusive():
        qs=loadqs('probe' if mode=='probe' else 'candidate_pool')
        pin(out/'config.json',dict(params=params,model=api.MODEL,lean=lean_version(),pool=sha(qs),protocol=fhash(ROOT/'protocol.py')))
        configure(read(ROOT/'shield.json'))
        with LeanPool() as lean,ThreadPoolExecutor(12) as net,ThreadPoolExecutor(3) as teams:
            if mode=='probe':probe(qs,teams)
            else:
                import main_stage
                main_stage.run(qs,teams,arm)
