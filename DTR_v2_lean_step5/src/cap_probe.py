"""One extra round only. Approved calibration payloads are bound to 24 hashes.
No answer is applied to a state. No new question, suffix arm or follow-on.
The regular 2048 transport stays untouched.
"""
import argparse,time
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal as D
from common import *
from cap_plan import load,CAPS
import budget,desk,team
from pilot import selected
from verifier import Worker
LOG=budget.LOG
STEP=budget.STEP
def verify_jobs(q,code,plan,require_controls=True):
    i=q['id'];spec=plan['trials'][i]
    require(code in CAPS and [i,code] in plan['order'],'cap scope')
    priv,c0,h,cfg=team.fork(q,'on0')
    require(h==spec['frozen'] and q['decl_sha']==spec['decl'],'snapshot drift')
    work=[]
    for s in range(1,5):
        job,visible,public=team.fixed_request(q,4,s,priv[s-1],c0,[],cfg)
        require(sha(job)==spec['base'][s-1] and job['max_tokens']==2048 and job['reasoning_effort']=='low','wrong control')
        if require_controls:
            for control in plan['ordinary_controls']:
                a=read(STEP/i/control/f'1.{s}.json')
                require(a['request']==job and a['request_sha']==sha(job),'control mismatch')
        p=dict(job,max_tokens=4096,reasoning_effort=code.split('_')[1])
        require(sha(p)==spec[code][s-1],'alternative probe changed')
        require(256+sum(len(m['content'].encode()) for m in p['messages'])<=13000,'oversize')
        work.append((p,visible,public,priv[s-1]))
    return work
def enabled(plan):
    expected=len(selected()[0])+7*len(plan['trials'])
    files=list((LOG/'runs').glob('*/*.json'))
    require(len(files)==expected and all(len(read(f)['events'])==12 for f in files),'regular calibration not complete')
    require(len(plan['order'])==6 and plan['max_extra_calls']==24 and plan['cny_total_cap']==35 and plan['start_spend_max']==20,'wrong limits')
    require(not (ROOT/'GATE1_CLOSED').exists(),'closed')
    require(read(LOG/'fixtures_exact.json')['ok'],'fixture failure')
    return 12*expected
def reservation(before,planned,total,existing):
    require(before['currency']=='CNY' and 0<=D(before['delta'])<D('32.50'),'stop budget')
    stream=rows(LOG/'billing.jsonl');start=next(x for x in stream if x['label']=='Gate1_guard_baseline')
    known=len(list(STEP.glob('*/*/*.json')))
    require(known==before['success_calls']-start['success_calls']==total+existing,'missing or extra traffic')
    require(0<=existing<=24 and 1<=planned<=4 and existing+planned<=24,'extra call ceiling')
    above=max(D(x['delta']) for x in stream)
    require(existing>0 or above<D('20'),'no room for optional calibration')
    dx={k:before[k]-start[k] for k in ['input_tokens','cache_read_tokens','output_tokens']}
    require(min(dx.values())>=0,'counters')
    pressure=(D(12)*(dx['input_tokens']+dx['cache_read_tokens'])+D(33)*dx['output_tokens'])/10**6
    # Overall remaining allocation check at entry and each charged wave.
    # 20 and 60 CNY/1M on 13,000 + 4096 tokens is <0.51 per call.
    require(max(above+D('.55')*min(12,known),pressure)+D('.55')*planned<=D('35'),'insufficient residual budget')
    require(above+D('.55')*(24-existing)<=D('35'),'insufficient remaining allocation')
def transmit(q,code,plan,work,total):
    i=q['id'];label=f'{i}.{code}.r1'
    files=[STEP/i/code/f'1.{k}.json' for k in range(1,5)]
    for k,f in enumerate(files):
        if f.exists():require(read(f)['request_sha']==sha(work[k][0]),'stored response drift')
    final=plan['order'][-1]==[i,code];retry=None;attempt=0
    while True:
        todo=[k for k,f in enumerate(files) if not f.exists()]
        if not todo:break
        if retry is not None:todo=retry
        elif len(todo)==4:
            budget.wait_window(label)
            todo=todo[:1]
        elif final:
            if todo==[3]:budget.wait_window(label+'.last')
            todo=todo[:2]
        wave=label+'.s'+''.join(str(k+1) for k in todo)+'.try'+str(attempt)
        receipt=LOG/'transmissions'/(wave+'.json')
        require(not receipt.exists(),'ambiguous attempt requires reconciliation')
        before=desk.cost(wave+'.pre')
        known=len(list(STEP.glob('*/cap_*/*.json')))
        reservation(before,len(todo),total,known)
        begin=utctime()
        digests=[sha(work[k][0]) for k in todo]
        require(digests==[plan['trials'][i][code][k] for k in todo],'nonplanned sensitivity')
        put(receipt,dict(utc=begin,seats=todo,digests=digests,before=before),locked=True)
        with ThreadPoolExecutor(max_workers=len(todo)) as pool:
            futures={k:pool.submit(budget.send,work[k][0]) for k in todo}
            values={k:fv.result() for k,fv in futures.items()}
        good=[];bad=[]
        for k,v in values.items():
            if v['valid']:
                put(files[k],dict(request_sha=sha(work[k][0]),request=work[k][0],batch=wave,seat=k+1,utc_start=begin,**v),locked=True)
                good.append(k)
            else:
                append(LOG/'failed.jsonl',dict(batch=wave,seat=k+1,**v))
                bad.append(k)
        after=budget.reconcile(wave,before,len(good))
        charge=D(after['used'])-D(before['used'])
        append(LOG/'batches.jsonl',dict(batch=wave,q=i,arm=code,r=1,seats=[k+1 for k in todo],success=len(good),before=before,after=after,paid=str(charge)))
        print(wave,'returned',len(good),'cumulative',after['delta'],flush=True)
        require(after['success_calls']==before['success_calls']+len(good) and charge<=D('1.50'),'unexpected traffic or cost')
        require(all(values[k]['model']=='step-5' and values[k]['usage']['completion_tokens']<=4096 for k in good),'bad model or usage')
        if bad:
            require(all(values[k].get('http') in (429,500,502,503,504) for k in bad) and attempt<2,'unsettled or permanent failure')
            time.sleep((6,20)[attempt]);retry=bad;attempt+=1
        else:retry=None;attempt=0
    return [read(f) for f in files]
def judge(q,code,work,records,w):
    events=[]
    for j,(x,(req,vis,pub,me)) in enumerate(zip(records,work),1):
        require(x['seat']==j and x['request']==req and x['request_sha']==sha(req),'cap payload')
        e,_,_=team.solve(w,q,4,j,x,vis,pub,me)
        for k in ('full','lemma'):
            if e.get(k):e[k].pop('seconds',None)
        events.append(e)
    return dict(id=q['id'],arm=code,decl_sha=q['decl_sha'],origin=team.load_frozen(q)['sha'],
        one_round=True,events=events,solved=any(e['verified'] for e in events))
def main(mode):
    plan=load();qs={x['id']:x for x in selected()[0]}
    if mode=='check':
        for i,c in plan['order']:verify_jobs(qs[i],c,plan,False)
        print('offline only: 24 planned per-seat hashes, no prompt or state changes');return
    total=enabled(plan) if mode=='measure' else None
    import contextlib
    with (budget.Guard(3) if mode=='measure' else contextlib.nullcontext()),Worker(exact=True) as w:
        for i,c in plan['order']:
            q=qs[i];work=verify_jobs(q,c,plan)
            if mode=='measure':records=transmit(q,c,plan,work,total)
            else:records=[read(STEP/i/c/f'1.{j}.json') for j in range(1,5)]
            out=judge(q,c,work,records,w)
            p=LOG/'cap_judgments'/i/(c+'.json')
            if mode=='measure':put(p,out,locked=True)
            else:require(read(p)==out,'paired probe changed on independent replay')
            print(i,c,'count',len(out['events']),'checked',sum(e['verified'] for e in out['events']),flush=True)
    if mode=='recheck':put(ROOT/'analysis/cap_review.json',dict(verified=True,received=24,controls=36,plan_sha=sha(plan)))
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=('check','measure','recheck'))
    main(parser.parse_args().mode)
