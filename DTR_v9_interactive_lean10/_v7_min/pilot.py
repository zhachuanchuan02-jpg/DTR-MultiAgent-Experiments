from protocol import *
from verifier import LeanPool,lean_version
from transport import call,PARAM
from concurrent.futures import ThreadPoolExecutor
import argparse,budget
from selection import select,WIDTH
DS='thinking' in PARAM
ZERO,KEEP,FACT_ONLY,OFF=ARMS
RETAIN=ARMS[1:]
configure(read(ROOT/'shield.json'))
out=ROOT/'run'

def history(base,snap):
    chain=[]
    for r in (1,2):
        obj=check_sha(read(base/'prefix'/f'r{r}.json'),'history')
        require(obj['parent']==sha(chain[-1] if chain else None),'prefix parent')
        chain.append(obj['items'])
    require(sha(chain)==snap['history'] and read(base/'prefix/snapshot.json')==snap,'prefix drift')
    return chain[-1]

def state(a,r,i,prev,snap,r2):
    require((a=='prefix' and r in (1,2)) or (a in ARMS and r in (3,4,5)),'phase')
    keep=r==3 and a in RETAIN and i==1
    source=(r2 if keep else []) if r==3 else prev
    if r==1 or (r==3 and not keep):
        return blank(),[],None
    require([c['seat'] for _,_,c in source]==list(SEATS),'incomplete round')
    peers=[]
    for _,_,card in source:
        j=card['seat']
        if j==i or (r>=4 and a==OFF and j==1):continue
        if r>=4 and a==FACT_ONLY and j==1 and not card['facts']:continue
        peers.append(dict(card,tip='') if r>=4 and a==FACT_ONLY and j==1 else card)
    return source[i-1][1],peers,source[i-1][2]

def request_data(q,a,r,i,prev,snap,r2):
    me,peers,prior=state(a,r,i,prev,snap,r2)
    msg,vis,pub=fixed_request(q,r,i,me,[],peers,OPTIONS)
    text=BAN+msg[0]['content']+'\n\n'+msg[1]['content']
    if r in (3,4):
        text=text.rsplit(' TIP is public.',1)[0]+' TIP may convey useful mathematical ideas from your notes. Do not include private IDs or scripts. Any new FACT must have a self-contained justification.'
    require(set(vis)==set(me['own']).union(*(c['facts'] for c in peers)),'visible drift')
    return dict(prompt=text,peers=[c['seat'] for c in peers],visible=sorted(vis)),vis,pub,me,prior

def validate(folder,q,a,r,i,prev,snap,r2):
    data,*_=request_data(q,a,r,i,prev,snap,r2)
    stem=folder/f'r{r}s{i}'
    require(read(stem.with_suffix('.input'))==data,'input drift')
    digest=sha(canonical(dict(messages=[dict(role='user',content=data['prompt'])],**PARAM)))
    require(read(stem.with_suffix('.reply'))['request_sha']==digest,'request drift')

def run(q,a,snap=None):
    folder=out/q['id']/a
    prefix=a=='prefix'
    r2=history(folder.parent,snap) if a in RETAIN else []
    prev=[]
    rounds=[]
    for r in ([1,2] if prefix else [3,4,5]):
        path=folder/f'r{r}.json'
        if path.exists():
            obj=check_sha(read(path),path.name)
            require(obj['parent']==sha(prev or snap),'parent drift')
            for i in SEATS:validate(folder,q,a,r,i,prev,snap,r2)
            for i,(e,_,_) in enumerate(obj['items'],1):
                response=read(folder/f'r{r}s{i}.reply')
                require(e['reply_sha']==sha(response['content']) and e['req_sha']==response['request_sha'],'reply drift')
            prev=obj['items']
            rounds.append(prev)
            continue
        def seat(i):
            data,vis,pub,me,prior=request_data(q,a,r,i,prev,snap,r2)
            pin(folder/f'r{r}s{i}.input',data)
            response=call(folder/f'r{r}s{i}.reply',data['prompt'])
            return lean.submit(solve_and_card,q,r,i,response,vis,pub,me,prior).result()
        items=list(net.map(seat,SEATS))
        pin(path,sealed(dict(parent=sha(prev or snap),items=items)))
        prev=items
        rounds.append(items)
        print(now(),q['id'],a,r,'wins',sum(e['verified'] for e,_,_ in items),flush=True)
    if prefix:
        snap=dict(history=sha(rounds),solved=any(e['verified'] for e,_,_ in sum(rounds,[])))
        pin(folder/'snapshot.json',snap)
        return snap

def experiment(pool,n):
    with ThreadPoolExecutor(WIDTH) as jobs:
        print(now(),'prefix window',WIDTH,'seats',WIDTH*len(SEATS),flush=True)
        chosen=select(pool,n,lambda q:jobs.submit(run,q,'prefix'))
        pin(out/'cohort.json',[q['id'] for q,s in chosen])
        tasks=((q,a,s) for j,(q,s) in enumerate(chosen)
               for a in ARMS[j%4:]+ARMS[:j%4])
        for _ in jobs.map(lambda task:run(*task),tasks):pass
    pin(out/'end.json',dict(target=n,enrolled=len(chosen),exhausted=len(chosen)<n))
    from report import report
    report(out)

def main():
    global net,lean
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=100)
    p.add_argument('--live',action='store_true')
    p.add_argument('--max-attempts',type=int)
    if DS:p.add_argument('--thinking',choices=['disabled','enabled'],default='disabled')
    else:p.add_argument('--max-used-7d',type=float,default=95)
    opt=p.parse_args()
    if DS:
        PARAM.update(thinking=dict(type=opt.thinking),max_tokens=8192 if opt.thinking=='enabled' else 4096)
    path=ROOT/'pool/eligible.json'
    require(fhash(path)==(ROOT/'pool/digest').read_text().strip(),'pool drift')
    pool=read(path)
    if not 1<=opt.n<=len(pool):p.error(f'need 1..{len(pool)} candidates, no reuse')
    print('candidates',len(pool),'target',opt.n,PARAM,'reasoning_effort:',PARAM['reasoning_effort'],flush=True)
    if not opt.live:return
    with exclusive(),(ROOT.parent/'.dtr_astra_low_mathlib100.lock').open('a') as shared:
        fcntl.flock(shared,fcntl.LOCK_EX|fcntl.LOCK_NB)
        pin(out/'plan.json',dict(pool=pool,n=opt.n,arms=list(ARMS),params=PARAM,
            code={f.name:fhash(f) for f in [*ROOT.glob('*.py'),ROOT/'shield.json',ROOT/'lean_env/WorkerExact.lean',ROOT/'lean_env/runlean']}))
        budget.active=budget.Budget(out,opt.max_attempts,getattr(opt,'max_used_7d',None))
        print(lean_version(),flush=True)
        with LeanPool() as lean,ThreadPoolExecutor(WIDTH*len(SEATS)) as net:experiment(pool,opt.n)
if __name__=='__main__':main()
