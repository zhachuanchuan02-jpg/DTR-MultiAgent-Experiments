"""The only paid transport. Only Gate 1.5 eight IDs and at most four unsolved
snapshots with six actual arms, an idempotent local ledger and a global lock.
A blocked/ambiguous request is accounted for before any subsequent send.
"""
import os, re, sys, time, fcntl, urllib.error, decimal, json
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal as D
from common import *
import desk
LOG=ROOT/'logs'
STEP=LOG/'calls'
from limits import *
def token_fields(usage):
    safe={}
    for name in ['prompt_tokens','completion_tokens','total_tokens','prompt_cache_hit_tokens','prompt_cache_miss_tokens','reasoning_tokens','cache_read_input_tokens']:
        if type(usage.get(name))==int:safe[name]=usage[name]
    for kind in ('prompt_tokens_details','completion_tokens_details'):
        for k in ('reasoning_tokens','cached_tokens','text_tokens'):
            v=(usage.get(kind) or {}).get(k)
            if type(v)==int:safe[k if k!='text_tokens' else kind+'_'+k]=v
    for k in ('cost','total_cost','amount'):
        if isinstance(usage.get(k),(float,int)):safe[k]=usage[k]
    return safe
def sanitized(s):
    if not isinstance(s,str): return ''
    if desk.config() in s or re.search(r'(?i)(?:sk-[a-zA-Z\d_-]{12,}|Bearer\s+\S{10,}|STEP_THESIS_API_KEY\s*=)',s):
        raise ValueError('sensitive content excluded')
    return s
def send(payload):
    t=time.monotonic()
    try:
        d=desk.request(payload,timeout=190)
        ch=d['choices'][0]; msg=ch['message']
        model=d.get('model','')
        require(bool(re.fullmatch(r'[a-zA-Z0-9./_-]{1,75}',model)),'unknown model identity')
        us=token_fields(d['usage'])
        require('prompt_tokens' in us and 'completion_tokens' in us,'missing usage')
        result=dict(valid=True,model=sanitized(model),usage=us,content=sanitized(msg.get('content') or ''),
                    finish=sanitized(ch.get('finish_reason') or '')[:45])
    except Exception as e:
        code=getattr(e,'code',0)
        result=dict(valid=False,failure=type(e).__name__,http=int(code) if isinstance(code,int) else 0)
        if isinstance(e,urllib.error.HTTPError) and code in (400,422):
            try:
                b=e.read(2048).decode().lower()
                result['parameters']=[s for s in ('seed','temperature','reasoning_effort','max_tokens','max_completion_tokens','response_format') if s in b]
            except Exception:pass
    return dict(**result,utc_end=utctime(),latency_s=round(time.monotonic()-t,3))
def reconcile(label,before,ok_count):
    after=desk.cost(label+'.post')
    for backoff in (2,4,8,16,30,60):
        if after['success_calls']>=before['success_calls']+ok_count and D(after['used'])>=D(before['used']):break
        time.sleep(backoff);after=desk.cost(label+'.settle')
    require(after['success_calls']>=before['success_calls']+ok_count,'billing lag')
    require(D(after['used'])>=D(before['used']) and D(after['delta'])<=MAX and D(after['used'])-BASE<=BOTH,'negative or excessive spend')
    return after
def is_terminal_arm(qid,arm):
    order=read(ROOT/'data/inspection.json')
    return qid==order[-1] and arm==arm_order(qid)[-1]
def wait_window(label):
    # The balance side of the meter has a roughly one-minute cache. Make
    # consecutive arms distinguishable without submitting billing-only queries
    # to the model. The GET itself never advances the proof process.
    import datetime
    ledger=rows(LOG/'billing.jsonl')
    high=max(D(row['delta']) for row in ledger)
    if not high:return
    first=next(row for row in ledger if D(row['delta'])==high)
    delta=time.time()-datetime.datetime.fromisoformat(first['utc']).timestamp()
    interval=130
    if 0<=delta<interval:
        print('meter separation',label,round(interval-delta,1),'s',flush=True)
        time.sleep(interval-delta)
    desk.cost(label+'.boundary')
class Guard:
    def __init__(self,concurrency=4):
        require(1<=concurrency<=4,'concurrency')
        self.concurrency=concurrency
    def __enter__(self):
        self.lock=(LOG/'dispatch.lock').open('a')
        fcntl.flock(self.lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        allowed()
        from pilot import selected
        _,self.plan=selected()
        return self
    def __exit__(self,*_):
        self.lock.close()
    def batch(self,q,arm,r,requests):
        allowed()
        qid=q['id']
        require(q in read(ROOT/'data/calibration.json'),'not a locked object')
        require(arm in ARMS and qid in self.plan['calibration'] and self.plan['calibration'][qid]==q['decl_sha'],'not a permitted pilot question')
        require(len(requests)==4 and r in (1,2,3),'not a full synchronized batch')
        if arm!='prefix':
            ids=read(ROOT/'data/inspection.json')
            from pilot import eligible
            require(ids==eligible() and qid in ids and len(ids)<=4,'outside Gate 1.5 subset')
            seal=read(ROOT/'data/frozen_order.json')
            require(seal['snapshots'][qid]==fhash(ROOT/'data/snapshots'/(qid+'.json')) and seal['inspection']==ids,'origin mismatch')
        for p in requests:
            require(set(p)<=set(('model','messages','max_tokens','reasoning_effort','seed','temperature')),'runtime options')
            require(len(p['messages'])==2 and p['messages'][1]['content'].startswith('Target\n'+declaration_for(q)+'\n'),'not the locked target')
            upper(p)
        label=f'{qid}.{arm}.r{r}'
        files=[STEP/qid/arm/f'{r}.{s+1}.json' for s in range(4)]
        for i,p in enumerate(files):
            if p.exists():require(read(p)['request_sha']==sha(requests[i]),'resume drift')
        tr=0
        while True:
            pending=[i for i,p in enumerate(files) if not p.exists()]
            if not pending:break
            # A deliberately isolated first request helps locate the delayed
            # debit of the PREVIOUS arm. No change to any solver's input.
            if r==1 and pending==[0,1,2,3] and tr==0:
                wait_window(label)
                pending=pending[:1]
            elif arm!='prefix' and r==3 and tr==0 and is_terminal_arm(qid,arm):
                if pending==[3]:wait_window(label+'.final_meter')
                pending=pending[:min(3,self.concurrency)]
            else:
                pending=pending[:self.concurrency]
            wave=label+'.s'+''.join(str(s+1) for s in pending)+'.try'+str(tr)
            require(tr<3,'retry limit')
            before=desk.cost(wave+'.pre')
            check_ledger(before,[requests[i] for i in pending],new=(r==1 and len(pending)==1 and pending[0]==0 and tr==0))
            start=utctime()
            req=LOG/'transmissions'/(wave+'.json')
            if req.exists(): raise RuntimeError('unsettled or repeated attempt, reconcile first')
            put(req,dict(utc=start,seats=pending,digests=[sha(requests[i]) for i in pending],before=before),locked=True)
            results={}
            with ThreadPoolExecutor(max_workers=self.concurrency) as pool:
                fut={i:pool.submit(send,requests[i]) for i in pending}
                for i in pending:
                    res=fut[i].result();results[i]=res
                    rec=dict(request_sha=sha(requests[i]),request=requests[i],batch=wave,seat=i+1,utc_start=start,**res)
                    if res['valid']:put(files[i],rec,locked=True)
                    else:append(LOG/'failed.jsonl',dict(batch=wave,seat=i+1,**res))
            ok=[x for x in pending if results[x]['valid']]
            after=reconcile(wave,before,len(ok))
            cost=D(after['used'])-D(before['used'])
            rec=dict(batch=wave,q=qid,arm=arm,r=r,seats=[i+1 for i in pending],success=len(ok),before=before,after=after,paid=str(cost))
            append(LOG/'batches.jsonl',rec)
            print(wave,'returned',len(ok),'desk_window',str(cost),'cumulative',after['delta'],flush=True)
            status=inspect(rows(LOG/'billing.jsonl'))
            require(status['high']<=MAX and status['project']<=BOTH,'meter ceiling')
            require(after['success_calls']==before['success_calls']+len(ok),'unexpected external traffic or ambiguity')
            require(all(results[i]['usage']['completion_tokens']<=requests[i]['max_tokens'] and 'step-5' in results[i]['model'].lower() for i in ok),'unexpected model or generation cap')
            if len(ok)==len(pending):
                tr=0
                continue
            require(all(v['valid'] or v.get('http') in (429,500,502,503,504) for v in results.values()),'unknown completion or permanent error; reconcile before retry')
            if tr<2:time.sleep((6,20)[tr])
            tr+=1
        require(all(p.exists() for p in files),'batch incomplete')
        return [read(p) for p in files]
def declaration_for(q):
    from verifier import declaration,check_target
    check_target(q)
    return declaration(q)
