"""Stratified secondary checks for failed submissions with a reproducible action hash.
No inference. Does not claim coverage of unavailable original HTTP transcripts.
"""
from recovery_barriers import *
from negative import NegativeWorker,category
from verifier import prepare,source
def recover(e,s,q):
    # Main proof is recorded preferentially, otherwise the justification is retained.
    # Accept only untruncated text and joint hashes of all three action fields.
    last=s['last']
    if replay.nt(last)>=380:return
    body=last if e['attempted'] else ''
    if not e['attempted']:just=last
    elif (e['lemma'] or {}).get('ok'):just=getcode(e['lemma'],q)
    else:just=''
    if sha([' '.join(x.split()) for x in (e['lemma_goal'],just,body)])!=e['action']:return
    return {'lemma':just,'full':body}
def draw():
    plan=read(DATA/'plan.json')['body']['questions'];strata=Counter();elig=defaultdict(list)
    for row in csvrows(OUT/'saved_seats.csv'):
        p,a,r,i=row['p'],row['arm'],int(row['r']),int(row['seat'])
        rc=read(folder(p,a)/f'{r}.json')['body'];e=rc['events'][i-1];q=plan[p]
        parts=recover(e,rc['priv'][i-1],q)
        for k in ('full','lemma'):
            c=category(e,k)
            if not c:continue
            st=(phase(a),core(a),q['domain'],k,c);strata[st]+=1
            if not parts or c not in ('empty','identical') and not parts[k]:continue
            elig[st].append((p,a,r,i,k))
    selections=[]
    for st in sorted(strata):
        g=elig[st];n=min(len(g),1+len(g)//45,4)
        for t in sorted(g,key=lambda x:sha(['main-step5-failure-audit-v1',x]))[:n]:
            selections.append(dict(stratum=st,slot=t,population=strata[st],eligible=len(g)))
    put(DR/'failure_sample.json',dict(phase='PARTIAL',total_failed=sum(strata.values()),all_strata=len(strata),eligible_count=sum(map(len,elig.values())),
        eligible_strata=sum(bool(g) for g in elig.values()),selected=len(selections),selection=selections,code=fhash(Path(__file__))),locked=True)
    print('eligible failure checks',sum(map(len,elig.values())),sum(bool(g) for g in elig.values()),'strata. Chosen',len(selections),'of',sum(strata.values()))
def execute():
    require((ROOT/'DISPATCH_STOPPED').exists() and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'stale run')
    prior=read(DR/'failure_sample.json');require(prior['code']==fhash(Path(__file__)),'changed sample')
    qs=read(DATA/'plan.json')['body']['questions']
    def context(p,a,r,i,kind,event,memory):
        ids=set(event['visible_in']);data={}
        if kind=='full' and (event['lemma'] or {}).get('ok'):ids.add(f'L{r}{i}')
        for key in ids:
            u,v=int(key[1]),int(key[2]);arm='prefix' if u<3 else a
            forerunner=read(folder(p,arm)/f'{u}.json')['body']['events'][v-1];obj=forerunner['lemma']
            require(obj and obj['ok'] and obj['decl_sha']==qs[p]['decl_sha'],'lemma context')
            data[key]=dict(id=key,decl_sha=obj['decl_sha'],items=obj['items'])
        return data
    logfile=DR/'failure_journal.jsonl'
    saved=rows(logfile) if logfile.exists() else []
    with NegativeWorker() as w:
        for j,s in enumerate(prior['selection']):
            p,a,r,i,k=s['slot'];q=qs[p];b=read(folder(p,a)/f'{r}.json')['body']
            ev=b['events'][i-1];mem=b['priv'][i-1]
            c=category(ev,k);txt=recover(ev,mem,q)[k]
            side=(f'L{r}{i}',ev['lemma_goal']) if k=='lemma' else None
            desc=sha([q['decl_sha'],s,ev['action'],txt,ev['visible_in']])
            if j<len(saved):require(saved[j]['binding']==desc,'sample drift');continue
            methods='lean';start=utctime()
            if c=='empty':
                require(not txt,'nonempty proof');methods='empty';z={'ok':False,'error':'no PROOF submitted'}
            elif c=='identical':
                require(''.join(q['goal'].split())==''.join(ev['lemma_goal'].split()),'target');methods='identical';z={'ok':False,'error':'identical to target'}
            else:
                vis=context(p,a,r,i,k,ev,mem)
                if not w.proc:w.start()
                try:z=w.verify(q,txt,vis,side)
                except TimeoutError:methods='timeout';z={'ok':False,'error':'timeout'}
                if z.get('error','').startswith('safety:'):methods='filter'
            append(logfile,dict(binding=desc,slot=s['slot'],method=methods,accepted=z['ok'],same_error=z.get('error')==ev[k].get('error'),
                original_error=sha(ev[k].get('error','')),error=sha(z.get('error','')),start=start,end=utctime()))
            if (j+1)%80==0:signal('sample checked',j+1,prior['selected'])
    results=rows(logfile)
    require(len(results)==prior['selected'],'sample coverage')
    summary={k:v for k,v in prior.items() if k!='selection'}
    summary.update(methods=dict(Counter(x['method'] for x in results)),unexpected_acceptances=sum(x['accepted'] for x in results),same_error=sum(x['same_error'] for x in results),journal=fhash(logfile),gate=False)
    put(OUT/'NegativeAuditPartial.json',summary)
    print('partial negative checks',summary)
if __name__=='__main__':{'sample':draw,'check':execute}[sys.argv[1]]()

