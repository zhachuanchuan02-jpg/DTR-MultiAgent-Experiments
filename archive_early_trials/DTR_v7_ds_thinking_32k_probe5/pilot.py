from protocol import *
from verifier import LeanPool,lean_version
from transport import call,PARAM
from binders import args
from concurrent.futures import ThreadPoolExecutor
import argparse
ARMS=['T0_blank_on','T1_lemma_on','T2_idea_on','T3_fail_on','T4_all_off']
OFF=ARMS[4]
KEEP='T5_keep1_on'
FACT_ONLY='T6_keep1_fact_only'
RETAIN=(KEEP,FACT_ONLY)
ALL=ARMS+list(RETAIN)
def arms(out):return ALL
def output(n):
    require(n==50,'thinking50 only')
    return ROOT/'main50'
configure(read(ROOT/'shield.json'))

def load_pool():
    path=ROOT/'pool/priority230.jsonl'
    require(fhash(path)=='b4c2b3dcb7a1324318d8b6a6c89fd700edceff7721e1d7eb06aa22ef347890fd','pool drift')
    pool=list(map(json.loads,path.read_text().splitlines()))
    for k in ('id','decl_sha','type_hash'):
        require(len(pool)==len({q[k] for q in pool})==230,'duplicate')
    for i,q in enumerate(pool,1):
        check_target(q)
        require(q['domain'] in DOM and q['position']==i and q['assignment']['roles']==list(SEATS),'schema')
        require(q['args'] is not None and args(q['binders'])==q['args'],'binders')
    return pool

def metadata():
    pool=load_pool()
    return dict(pool=pool,arms=ALL,params=PARAM,priority=[q['id'] for q in pool[:50]])

def plan(out):
    meta=metadata()
    pin(out/'plan.json',meta)
    return meta['pool']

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
def history(base,snap):
    chain=[]
    for r in (1,2):
        obj=read(base/'prefix'/f'r{r}.json')
        require(obj['parent']==sha(chain[-1] if chain else None),'prefix parent')
        chain.append(obj['items'])
    require(sha(chain)==snap['history'] and read(base/'prefix/snapshot.json')==snap,'prefix drift')
    return chain[-1]

def state(a,r,i,prev,snap,r2):
    keep=r==3 and a in RETAIN and i==1
    source=r2 if keep else prev
    me=source[i-1][1] if source else initial(a,snap and snap['notes'],i)
    peers=[c for _,_,c in source if c['seat']!=i and a!=OFF]
    if a==FACT_ONLY and r in (4,5) and i!=1:
        peers=[dict(c,tip='') if c['seat']==1 else c for c in peers]
    expected=r==2 or keep or (r>=4 and a!=OFF)
    require([c['seat'] for c in peers]==([j for j in SEATS if j!=i] if expected else []),'visibility')
    if r==3 and not keep:
        require(not source and me==(initial(a,snap['notes'],1) if i==1 and a in ARMS[1:] else blank()),'leak')
    return me,peers,source[i-1][2] if source else None

def request_data(q,a,r,i,prev,snap,r2):
    me,peers,prior=state(a,r,i,prev,snap,r2)
    msg,vis,pub=fixed_request(q,r,i,me,[],peers,OPTIONS)
    text=BAN+msg[0]['content']+'\n\n'+msg[1]['content']
    if r in (3,4):
        text=text.split(' TIP is public.')[0]+' TIP may convey useful mathematical ideas from your notes. Do not include private IDs or scripts. Any new FACT must have a self-contained justification.'
    require(set(vis)==set(me['own']).union(*(c['facts'] for c in peers)),'visible drift')
    return dict(prompt=text,peers=[c['seat'] for c in peers],visible=sorted(vis)),vis,pub,me,prior

def validate(folder,q,a,r,i,prev,snap,r2):
    data,*_=request_data(q,a,r,i,prev,snap,r2)
    stem=folder/f'r{r}s{i}'
    require(read(stem.with_suffix('.input'))==data,'input drift')
    digest=sha(canonical(dict(messages=[dict(role='user',content=data['prompt'])],**PARAM)))
    require(read(stem.with_suffix('.reply'))['request_sha']==digest,'request drift')

