from protocol import *
from verifier import LeanPool,lean_version
from transport import call,PARAM
from binders import args
from concurrent.futures import ThreadPoolExecutor
import argparse
ARMS=['T0_blank_on','T1_lemma_on','T2_idea_on','T3_fail_on','T4_all_off']
REFDIR=ROOT/'_ref/DTR_v5_ds_v41_flash'
configure(read(ROOT/'shield.json'))
def plan(out):
    used={x['id'] for x in read(REFDIR/'main72/plan.json')}
    rows=lambda p:list(map(json.loads,p.read_text().splitlines()))
    old=[x for x in rows(REFDIR/'pool/candidate_pool_v2_72.jsonl') if x['id'] in used]
    require(len(old)==len(used)==72,'plan')
    excluded={x['id']:[] for x in old}
    pool=[]
    for q in rows(ROOT/'_ref/DTR_v3_golden/pool/stage2_pool.jsonl'):
        hits=[x['id'] for x in old if x['id']==q['id'] or x['name']==q['src_name'] or any(x[k]==q[k] for k in ('type_hash','decl_sha'))]
        if hits:
            for id in hits:excluded[id].append(q['id'])
            continue
        check_target(q)
        z={k:q[k] for k in ('id','position','domain','goal','binders','opens','decl_sha','type_hash')}
        z.update(args=args(q['binders']),assignment=dict(roles=[1,2,3,4]))
        require(z['args'] is not None,'binder')
        pool.append(z)
    pin(out/'excluded.json',excluded)
    pin(out/'plan.json',dict(pool=pool,arms=ARMS,params=PARAM))
    return pool

def notes(rounds):
    facts={}
    ideas=[]
    fails=[]
    for e,p,c in sum(rounds,[]):
        if e['quarantined']:continue
        fid=f"L{e['round']}{e['seat']}"
        f=p['own'].get(fid)
        if f and f['goal'] not in [v['goal'] for v in facts.values()]:facts[fid]=f
        tip=c['tip'].strip()
        if tip and not re.search(r'(?i)\b(?:L\d\d|sorry|admit|NONE|failed|error|avoid)\b|:=|```',tip) and not suspicious(tip) and tip not in ideas:ideas.append(tip)
        if e['attempted'] and e['error'] and e['full_class'] not in ('policy','empty'):
            line='Failed '+', '.join(dict.fromkeys(e['tactics'][:8]))+' | '+e['error'].split('|')[0]
            if not suspicious(line) and line not in fails:fails.append(line)
    return dict(lemma=facts,idea=ideas,fail=fails)
def initial(a,n,i):
    p=blank()
    if i==1 and a in ARMS:
        k=ARMS.index(a)
        if k in (1,4):p['own']=n['lemma'].copy()
        p['note']='\n'.join([label+'\n'+'\n'.join(n[t]) for j,t,label in [(2,'idea','Strategy hints (unchecked)'),(3,'fail','Previous unsuccessful attempts')] if k in (j,4) and n[t]])
    return p
def run(q,a,snap=None):
    folder=out/q['id']/a
    prefix=a=='prefix'
    prev=[]
    rounds=[]
    for r in ([1,2] if prefix else [3,4,5]):
        path=folder/f'r{r}.json'
        if path.exists():
            obj=read(path)
            require(obj['parent']==sha(prev or snap),'parent drift')
            prev=obj['items']
            rounds.append(prev)
            continue
        def seat(i):
            me=prev[i-1][1] if prev else initial(a,snap and snap['notes'],i)
            peers=[c for _,_,c in prev if c['seat']!=i and a!=ARMS[-1]]
            msg,vis,pub=fixed_request(q,r,i,me,[],peers,OPTIONS)
            text=BAN+msg[0]['content']+'\n\n'+msg[1]['content']
            if r in (3,4):
                text=text.split(' TIP is public.')[0]+' TIP may convey useful mathematical ideas from your notes. Do not include private IDs or scripts. Any new FACT must have a self-contained justification.'
            require(len(peers)==(3 if r==2 or r>=4 and a!=ARMS[-1] else 0),'visibility')
            if r==3 and (i!=1 or a==ARMS[0]):require(me==blank() and not vis,'leak')
            pin(folder/f'r{r}s{i}.input',dict(prompt=text,peers=[c['seat'] for c in peers],visible=sorted(vis)))
            response=call(folder/f'r{r}s{i}.reply',text)
            return lean.submit(solve_and_card,q,r,i,response,vis,pub,me,prev[i-1][2] if prev else None).result()
        items=list(net.map(seat,SEATS))
        put(path,dict(parent=sha(prev or snap),items=items))
        prev=items
        rounds.append(items)
        print(now(),q['id'],a,r,'wins',sum(e['verified'] for e,_,_ in items),flush=True)
    if prefix:
        snap=dict(notes=notes(rounds),history=sha(rounds),solved=any(e['verified'] for e,_,_ in sum(rounds,[])))
        pin(folder/'snapshot.json',snap)
        return snap
def main(n):
    pool=plan(out)
    if not (out/'clock.json').exists():put(out/'clock.json',dict(start=time.time()))
    quota={d:n//4+int(j<n%4) for j,d in enumerate(DOM)}
    chosen=[]
    with ThreadPoolExecutor(6) as jobs:
        while len(chosen)<n:
            batch=[]
            for q in pool:
                d=q['domain']
                if quota[d]>sum(t['domain']==d for t in batch):batch.append(q)
                if len(batch)==6:break
            require(batch,'pool exhausted')
            for q,s in zip(batch,jobs.map(lambda t:run(t,'prefix'),batch)):
                pool.remove(q)
                if not s['solved']:
                    chosen.append((q,s))
                    quota[q['domain']]-=1
        chosen.sort(key=lambda t:t[0]['position'])
        pin(out/'cohort.json',[q['id'] for q,s in chosen])
        if not (out/'suffix.json').exists():put(out/'suffix.json',dict(start=time.time()))
        todo=[(q,ARMS[(j+i)%5],s) for j,(q,s) in enumerate(chosen) for i in range(5)]
        list(jobs.map(lambda t:run(*t),todo))
    if not (out/'end.json').exists():put(out/'end.json',dict(end=time.time()))
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--n',type=int,choices=[20,150],default=20)
    n=parser.parse_args().n
    out=ROOT/('pilot' if n==20 else 'formal')
    with exclusive():
        print(lean_version(),flush=True)
        with LeanPool() as lean,ThreadPoolExecutor(16) as net:main(n)
