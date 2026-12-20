"""Cover every failed action whose exact full visible response has been recovered.
Hash-verified 248 sample rechecks are reused. No guesses, response creation or inference.
"""
from recovery_content import *
from recovery_negative import NegativeWorker,category
def run():
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'stop required')
    sample=read(OUT/'ExactFailureRecheck.json')
    require(sample['journal']==fhash(DR/'exact_failures.jsonl') and not sample['accepted'] and sample['selected']==sample['identical_diagnostics'],'initial exact sample')
    initial={tuple(r['slot']):r for r in rows(DR/'exact_failures.jsonl')}
    prior=read(OUT/'ContentPartial.json');require(fhash(OUT/'exact_content_index.csv')==prior['evidence'] and fhash(ROOT/'src/recovery_content.py')==prior['source'],'content recovery drift')
    qs=read(DATA/'plan.json')['body']['questions'];strata=Counter();jobs=[]
    for t in csvrows(OUT/'exact_content_index.csv'):
        p,a,r,i=t['p'],t['arm'],int(t['r']),int(t['i'])
        event=read(folder(p,a)/f'{r}.json')['body']['events'][i-1];require(event['reply_sha']==t['reply_sha'],'wrong reply')
        for k in ['lemma','full']:
            c=category(event,k);slot=(p,a,r,i,k)
            if c is None:continue
            strata[(phase(a),core(a),qs[p]['domain'],k,c)]+=1
            if slot in initial:
                require(sha(event[k]['error'])==initial[slot]['original']==initial[slot]['diagnostic'],'prior sample')
                continue
            jobs.append(dict(slot=list(slot),reply_sha=t['reply_sha'],category=c))
    require(len(jobs)+len(initial)==sum(strata.values())==4232 and len(strata)==267,'changed scope')
    jobs.sort(key=lambda t:(t['category']=='resource',t['slot']))
    put(DR/'extended_schedule.json',dict(code=fhash(Path(__file__)),cases=jobs,original=fhash(DR/'exact_failures.jsonl')),locked=True)
    log=DR/'extended_results.jsonl';old=rows(log) if log.exists() else []
    with NegativeWorker() as worker:
        for j,t in enumerate(jobs):
            p,a,r,i,k=t['slot'];q=qs[p]
            barrier=read(folder(p,a)/f'{r}.json')['body'];ev=barrier['events'][i-1];mem=barrier['priv'][i-1]
            content,layout=exact(ev,mem,q);require(sha(content)==t['reply_sha'],'missing verified content')
            fields=replay.parse(content)
            body=fields['proof' if k=='full' else 'justify']
            seal=sha([t,body,q['decl_sha'],ev['visible_in'],ev[k]['error']])
            if j<len(old):
                require(old[j]['seal']==seal,'resume mismatch');continue
            kind=t['category'];mode='lean';begin=utctime()
            if kind=='empty':
                require(not body,'proof mismatch');mode='empty';res=dict(ok=False,error='no PROOF submitted')
            elif kind=='identical':
                require(''.join(fields['fact'].split())==''.join(q['goal'].split()),'identical');mode='identical';res=dict(ok=False,error='identical to target')
            else:
                seen=list(ev['visible_in']);deps={}
                if k=='full' and (ev['lemma'] or {}).get('ok'):seen.append(f'L{r}{i}')
                for key in seen:
                    x,y=int(key[1]),int(key[2]);arm='prefix' if x<=2 else a
                    n=read(folder(p,arm)/f'{x}.json')['body']['events'][y-1]['lemma']
                    require(n['decl_sha']==q['decl_sha'] and n['ok'],'context mismatch')
                    deps[key]=dict(id=key,decl_sha=n['decl_sha'],items=n['items'])
                side=(f'L{r}{i}',fields['fact']) if k=='lemma' else None
                if not worker.proc:worker.start()
                try:res=worker.verify(q,body,deps,side)
                except TimeoutError:mode='timeout';res=dict(ok=False,error='timeout')
                if res.get('error','').startswith('safety:'):mode='filter'
            append(log,dict(slot=t['slot'],seal=seal,method=mode,accepted=res['ok'],original=sha(ev[k]['error']),
                diagnostic=sha(res.get('error','')),same_error=res.get('error')==ev[k]['error'],begin=begin,end=utctime()))
            if (j+1)%400==0:signal('additional exact cases',j+1,len(jobs))
    data=list(initial.values())+rows(log)
    require(len(data)==len({tuple(x['slot']) for x in data})==4232,'coverage error')
    summary=dict(status='PARTIAL',gate=False,exact_response_texts=prior['total_exact'],covered_failed_actions=len(data),strata=len(strata),
        original_sample_included=len(initial),additional=len(jobs),identical_diagnostics=sum(x['same_error'] for x in data),
        methods=dict(Counter(x['method'] for x in data)),attempts_by_type=dict(Counter(t['slot'][-1] for t in data)),
        unexpected_acceptances=sum(t['accepted'] for t in data),journal=fhash(log),schedule=fhash(DR/'extended_schedule.json'))
    put(OUT/'ExtendedFailureReview.json',summary)
    signal('Extended exact-byte review',summary['covered_failed_actions'],summary['unexpected_acceptances'],summary['identical_diagnostics'])
if __name__=='__main__':run()
