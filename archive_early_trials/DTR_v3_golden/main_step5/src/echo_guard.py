"""Bounded acceptance of a duplicate theorem string in the same seat's signed last answer."""
from base import *
import sqlite3
from protocol import fixed_request,clip,parse,declaration,OPTIONS,branch
def check(q,arm,r,i,msg,db,record=True):
    require(arm and branch(arm) in ['on'+str(j) for j in range(5)]+['off'+str(j) for j in range(5)] and r in (3,4,5),'echo location')
    p=q['id'];freeze=read(DATA/'frozen'/(p+'.json'))
    m=read(DATA/'selection.json');f=freeze['body']
    require(m['origins'][p]==freeze['sha']==sha(f) and f['q']==q and not f['solved'],'echo origin')
    require(arm in m['allocation'][p]['repeat' if arm.startswith('rep_') else 'main'],'unplanned echo branch')
    require(not arm.startswith('rep_') or p in m['repeated'],'unplanned repetition')
    if r==3:
        require(i not in m['allocation'][p]['mask_order'][:int(arm[-1])],'cleared history')
        before=f['priv'][i-1];peers=[];prev='prefix'
    else:
        path=DATA/'rounds'/p/arm/(str(r-1)+'.json')
        require(path.is_file(),'missing quoted round')
        obj=read(path);x=obj['body']
        require(obj['sha']==sha(x) and x['meta']['origin']==freeze['sha'] and x['meta']['p']==p and x['meta']['branch']==arm,'echo branch')
        before=x['priv'][i-1];prev=arm
        peers=[c for c in x['board'] if c['seat']!=i] if branch(arm).startswith('on') else []
    req=fixed_request(q,r,i,before,f['board'],peers,OPTIONS,arm.startswith('rep_'))[0]
    require(req==msg,'echo reconstruction mismatch')
    z=db.execute("select id,answer,response_sha from seats where p=? and arm=? and r=? and i=? and status='ok'",(p,prev,r-1,i)).fetchone()
    require(z is not None,'echo receipt');ans=json.loads(z['answer'])
    require(sha(ans)==z['response_sha'] and ans['model']=='step-5','echo answer')
    parts=parse(ans['content']);history=clip(parts['proof'] or parts['justify'],380)
    line=declaration(q);marker='theorem DtrGoal ';text=msg['messages'][1]['content']
    require(history==before['last'] and history.count(marker)>=1 and history.count(line)==history.count(marker),'not an exact self quotation')
    require(text.count(marker)==1+history.count(marker) and ('\nLast own attempt\n'+history+'\nPrivate Lean feedback\n') in text,'echo outside own history')
    if record:append(LOG/'self_quotes.jsonl',dict(p=p,arm=arm,r=r,i=i,source=z['id'],response_sha=z['response_sha'],request_sha=sha(msg),decl_sha=q['decl_sha'],utc=utctime()))
def lock_check():
    fp=EV/'echo_amendment.json';ev=read(fp)
    require(fhash(fp)==(EV/'echo_amendment.sha256').read_text().split()[0],'supplement')
    require(ev['plan']==fhash(DATA/'plan.json') and ev['selection']==fhash(DATA/'selection.json'),'precommit change')
    for x,h in ev['files'].items():require(fhash(ROOT/x)==h,'amendment changed')
