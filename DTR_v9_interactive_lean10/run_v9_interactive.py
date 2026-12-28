"""Offline preflight by default. Live parallelism is across paired arms."""
import argparse
import itertools
import json
import os
import re
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor

import pilot_v8_v2 as p
import quota_v8_v2 as quota
from core import AUDIT, DATA, WORK, canonical, exclusive, pin, put, read, require, sha
from mathlib_search import META, blocked, rows, search_mathlib

v, t6 = p.v, p.t6
ARMS = ('T6_interactive','T8_interactive')
CMD = [x for x in p.transport.CMD if x != '--ephemeral']
TURNS, SECONDS, MAX_CHARS, MAX_TOKENS = 4, 300, 24000, 16000
RULES = """
Return ONE JSON object per turn, no markdown. Only the host can run actions.
{"action":"search","query":"name or keywords"}
{"action":"check","kind":"fact or proof","goal":"","body":"tactics only","binders":""}
{"action":"submit","tip":"","note":"","fact_goal":"","fact_body":"","proof":""}
Use lowercase fact or proof. Original binders are fixed. Leave proof goal empty.
For fact use a raw proposition, quantify extra locals inside it. Use tactics without by.
A successful full proof check immediately wins. Submit ends your seat. Use empty
strings for absent fields. On the last turn submit or check a complete proof.
"""


def cohort():
    batch = list(itertools.islice(p.cohort(),10))
    require([q['id'] for q,_,_ in batch]==read(p.prepare_pilot.LOCK)['pids'][:10], 'prefix mismatch')
    return batch


def request(q,arm,r,i,prev,snap,r2,candidates):
    if arm==ARMS[1]:
        data,vis,pub,me,prior,sk = p.request(q,r,i,prev,snap,r2,candidates)
    else:
        require(arm==ARMS[0], 'unknown arm')
        data,vis,pub,me,prior = t6.request_data(q,t6.FACT_ONLY,r,i,prev,snap,r2)
        sk = None
    data['prompt'] = data['prompt'].replace(t6.BAN,'Never invoke external tools.\n').replace(
        'Use these exact standalone markers ONCE each, in order. Provide only one final PROOF:',
        'Field meanings for submit (FACT = fact_goal, JUSTIFY = fact_body):') + RULES
    return data,vis,pub,me,prior,sk


def parse(text):
    decoder = json.JSONDecoder()
    for start in re.finditer(r'\{',text):
        try:
            a,_ = decoder.raw_decode(text,start.start())
        except ValueError:
            continue
        require(isinstance(a,dict) and all(isinstance(x,str) for x in a.values()),'JSON string fields required')
        keys = {'search':{'query'}, 'check':{'kind','body','goal','binders'},
                'submit':{'tip','note','fact_goal','fact_body','proof'}}
        require(a.get('action') in keys and set(a)-{'action'} <= keys[a['action']], 'invalid action')
        return a
    raise ValueError('expected one JSON object')


class Worker(v.Worker):
    deadline = float('inf')

    def remaining(self):
        left = self.deadline-time.monotonic()
        if left <= 0:
            raise TimeoutError('seat deadline')
        return left

    def recv(self,seconds):
        return super().recv(min(seconds,self.remaining()))

    def raw(self,job):
        self.remaining()
        result = super().raw(job)
        self.remaining()
        return result


def transport(prompt,guard,worker):
    require(guard is not None and not guard.stopped,'quota stopped')
    result = subprocess.run(CMD,input=prompt,capture_output=True,text=True,cwd=WORK,
        env=dict(CODEX_SQLITE_HOME=str(DATA), **{k:os.environ[k] for k in
                 ('HOME','PATH','LANG','TMPDIR') if k in os.environ}),timeout=worker.remaining())
    return p.transport.parse_response(result)


def check(worker,q,a,vis,fid):
    if a.get('binders') not in (None,'',q['binders']):
        return dict(ok=False,error='target binders are fixed')
    goal = a.get('goal','')
    if a.get('kind')=='proof' and goal in ('',q['goal']):
        return worker.verify(q,a.get('body',''),vis)
    if a.get('kind')=='fact' and not t6.suspicious(goal):
        return worker.verify(q,a.get('body',''),vis,side=(fid,goal))
    return dict(ok=False,error='invalid kind or goal')


def render(a):
    fields = [a.get(k,'') for k in ('tip','note','fact_goal','fact_body','proof')]
    if any(re.search(r'(?im)^\s*(?:\*\*)?(?:TIP|NOTE|FACT|JUSTIFY|PROOF)\b(?:\*\*)?\s*(?::|：|$)|```',x)
           for x in fields):
        raise ValueError('reserved marker in field')
    return '\n'.join(k+'\n'+x for k,x in zip(('TIP','NOTE','FACT','JUSTIFY','PROOF'),fields))


def finish(worker,q,r,i,ctx,a,log,arm,checked=None):
    data,vis,pub,me,prior,sk = ctx
    response = dict(content=render(a),request_sha=sha(data),finish=log['status'])
    # Reuse the audited result on a successful check, without another Lean round trip.
    class Accepted:
        def verify(self,target,body,visible,side=None):
            require(side is None and target==q and visible==vis and
                    v.prepare(q,body,vis)['items']==checked['items'],'check drift')
            return checked.copy()
    item = t6.solve_and_card(Accepted() if checked else worker,q,r,i,response,vis,pub,me,prior)
    e,new,card = item
    proof = t6.parse(response['content'])['proof']
    e.update(dispatch=sk, skeleton=None, filter=None, fills=None, strict=False, loose=False,
             direct=p.direct(e['full']) if e['verified'] else [], status=log['status'])
    if arm==ARMS[1] and not e['quarantined']:
        if not e['verified'] and r<5 and p.HOLE.search(proof):
            candidate,e['filter'] = p.skeleton(worker,q,proof,vis)
            if candidate:
                e['skeleton'] = dict(candidate,seat=i)
        if sk and e['verified']:
            e['strict'],e['loose'] = p.continued(sk['code'],proof)
        if sk and e['lemma'] and e['lemma']['ok']:
            fid = f'L{r}{i}'
            try:
                e['fills'] = p.fills(worker,q,sk,fid,{**vis,fid:new['own'][fid]})
            except TimeoutError:
                e['fill_timeout'] = True
    return item


def seat(worker,guard,q,arm,r,i,ctx,path,send=None):
    if send is None:
        send=transport
    data,vis,*_ = ctx
    if path.exists():
        log = t6.check_sha(read(path),path.name)
        require(log['input']==data,'seat input drift')
        if 'item' in log:
            return log['item']
    else:
        log = dict(input=data, turns=[], status='running', elapsed=0)
    turns = log['turns']
    start = time.monotonic()-log['elapsed']
    worker.deadline = start+SECONDS

    def save():
        log['elapsed'] = time.monotonic()-start
        put(path,t6.sealed(log))

    checked = None
    a = {}
    try:
        for turn in range(TURNS):
            if turn==len(turns):
                worker.remaining()
                if guard is not None:
                    guard.reserve()
                history = [dict(reply=x['reply'],feedback=x['feedback']) for x in turns]
                prompt = data['prompt']+'\nHistory: '+canonical(history)+f'\nTurn {turn+1}/{TURNS}'
                entry = dict(prompt_sha=sha(prompt))
                turns.append(entry)
                save()
                answer,usage = send(prompt,guard,worker)
                entry.update(reply=answer[:MAX_CHARS+1],usage=usage)
                save()
            entry = turns[turn]
            if 'reply' not in entry:
                log['status']='interrupted'
                break
            if (sum(len(x['reply']) for x in turns[:turn+1])>MAX_CHARS or
                sum(x['usage']['completion_tokens'] for x in turns[:turn+1])>MAX_TOKENS):
                log['status']='output_limit'
                break
            if 'feedback' in entry and not entry.get('win') and entry.get('action')!='submit':
                continue
            try:
                action = parse(entry['reply'])
                kind = action['action']
                if kind=='submit':
                    render(action)
            except ValueError as err:
                entry.update(action='invalid',feedback={'error':str(err)})
                save()
                continue
            entry['action']=kind
            if kind=='submit':
                a = action
                log['status']='submit'
                break
            if kind=='search':
                entry['feedback']=search_mathlib(action.get('query',''),q)
            else:
                entry['kind']=action.get('kind')
                res=check(worker,q,action,vis,f'L{r}{i}')
                entry['feedback']={k:res[k] for k in ('ok','error') if k in res}
                if res['ok'] and action['kind']=='proof':
                    checked=res
                    a={'proof':action['body']}
                    entry['win']=True
                    log['status']='check_win'
                    break
            save()
        else:
            log['status']='turn_limit'
        save()
        item=finish(worker,q,r,i,ctx,a,log,arm,checked)
    except (subprocess.TimeoutExpired,TimeoutError):
        log['status']='timeout'
        item=finish(worker,q,r,i,ctx,{},log,arm)
    finally:
        worker.deadline=float('inf')
    log['item']=item
    save()
    return item


def run_arm(worker,guard,batch,arm):
    q,snap,r2 = batch
    folder = p.OUT/q['id']/arm
    prev = []
    for r in range(3,6):
        candidates = [e['skeleton'] for e,_,_ in prev if e['skeleton']]
        items = []
        for i in t6.SEATS:
            ctx=request(q,arm,r,i,prev,snap,r2,candidates)
            item=seat(worker,guard,q,arm,r,i,ctx,folder/f'r{r}s{i}.json')
            items.append(item)
            if item[0]['verified']:
                break
        pin(folder/f'r{r}.json', t6.sealed(dict(parent=sha(prev or snap),items=items)))
        prev=items
        print(q['id'],arm,r,len(items),items[-1][0]['verified'],flush=True)
        if items[-1][0]['verified']:
            return


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--limit',type=int,choices=range(1,11),default=10)
    ap.add_argument('--resume',action='store_true')
    ap.add_argument('--live',action='store_true')
    opt=ap.parse_args()
    batch=cohort()[:opt.limit]
    print(v.lean_version(),len(rows()),'signatures',len(batch),'pairs')
    blocked()
    for q,s,h in batch:
        for arm in ARMS:
            for i in t6.SEATS:
                request(q,arm,3,i,[],s,h,[])
    if not opt.live:
        print('dry-run only')
        return
    guard=quota.Guard()
    with exclusive():
        plan=p.OUT/'plan.json'
        require(opt.resume or not plan.exists(),'existing run requires --resume')
        pin(plan,dict(params=t6.PARAM,arms=list(ARMS),index=read(META)['sha256'],
                      pids=[q['id'] for q,_,_ in cohort()],turns=TURNS,seconds=SECONDS,
                      chars=MAX_CHARS,tokens=MAX_TOKENS))
        guard.reserve()
        with Worker() as w1, Worker() as w2, ThreadPoolExecutor(2) as net:
            for pair in batch:
                jobs=[net.submit(run_arm,w,guard,pair,a) for w,a in zip((w1,w2),ARMS)]
                for job in jobs:
                    job.result()


if __name__=='__main__':
    main()
