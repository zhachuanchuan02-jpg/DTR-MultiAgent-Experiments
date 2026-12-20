import argparse,threading,concurrent.futures as cf,queue,signal
from contextlib import nullcontext
from protocol import *
from transport import BAN,BASE,STOP,CALLS,heartbeat,execute,guard,replay,argv,FIELDS,MODEL
FROZEN=DATA/'frozen'
ROUNDS=DATA/'rounds'
STAGE=DATA/'stage.json'
PLAN=DATA/'selection.json'
def key(p,a,r,i):return f'{p}-{a}-r{r}-s{i}'
def rd(p,a,r):return ROUNDS/f'{p}-{a}-{r}.json'
def fr(p):return FROZEN/(p+'.json')
def freeze(p,private,board,history):
    body=dict(p=p,decl_sha=QS[p]['decl_sha'],private=private,board=board,
              history=[sha(x) for x in history],solved=any(e['verified'] for u in history for e in u['events']))
    return dict(body=body,sha=sha(body))
def select():
    files={p:read(fr(p)) for p in QS}
    for p,x in files.items():
        require(x['sha']==sha(x['body']) and x['body']['decl_sha']==QS[p]['decl_sha'],'snapshot drift')
    lost=[p for p,x in files.items() if not x['body']['solved']]
    selected=balanced(lost)
    return dict(unsolved=lost,selected=selected,allocation=allocation(selected),origins={p:x['sha'] for p,x in files.items()})
def initial(p,arm,plan):
    if arm=='prefix':return [blank() for _ in SEATS],[],None
    x=read(fr(p))
    require(sha(x['body'])==x['sha']==plan['origins'][p],'snapshot change')
    cleared=resets(arm,plan['allocation'][p])
    return [blank() if i in cleared else v for i,v in enumerate(x['body']['private'],1)],x['body']['board'],x['sha']
def prompt_for(p,a,r,i,priv,old,board):
    peers=[c for c in board if c['seat']!=i] if a.startswith('on') else []
    require(len(peers)==(3 if r>=4 and a.startswith('on') else 0),'peer boundary')
    m,visible,public=fixed_request(QS[p],r,i,priv[i-1],board if a=='prefix' else old,peers,OPTIONS)
    text=BAN+m[0]['content']+'\n\n'+m[1]['content']
    require(not suspicious(text),'blindness failure')
    meta=dict(kind='seat',question=p,arm=a,round=r,seat=i,decl_sha=QS[p]['decl_sha'],
              role=QS[p]['assignment']['roles'][i-1],new_peers=[x['seat'] for x in peers],
              input_local=count(text),unit=UNIT)
    return text,meta,visible,public
def response(b):
    return dict(content=b['text'],request_sha=b['request_sha'],finish=b['finish_reasons'])
def process(worker,p,a,r,i,req,b,priv,board):
    text,meta,visible,public=req
    e,new,c=solve_and_card(worker,QS[p],r,i,response(b),visible,public,priv[i-1],board[i-1] if board else None)
    e.update(meta,attempt=b['key'],usage=b['usage'],output_local=count(b['text']),
             elapsed_ns=b['elapsed_ns'],tool_count=b['tool_count'],five_tag=parse(b['text'])['compliant'],
             truncated=b['truncated'])
    return e,new,c
def barrier(items,origin):
    return dict(origin=origin,events=[x[0] for x in items],priv=[x[1] for x in items],board=[x[2] for x in items])
