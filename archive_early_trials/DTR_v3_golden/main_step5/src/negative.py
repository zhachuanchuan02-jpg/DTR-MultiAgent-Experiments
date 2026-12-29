"""Deterministically stratify unsuccessful submissions. No model dispatch or mutation."""
from common import *
from replay import parse
from verifier import Worker,prepare,source
from timeout_diagnostic import LongerWait
from verify_tuples import Worker as LockedWorker
class NegativeWorker(LongerWait):
    verify=LockedWorker.verify
def category(e,k):
    v=e[k]
    if not v or v['ok']:return None
    err=v['error']
    if 'no PROOF' in err:return 'empty'
    if err=='identical to target':return 'identical'
    if err.startswith('safety:'):return 'safety'
    if re.search(r'heartbeat|timeout|timed out|recursion|resource limit',err,re.I):return 'resource'
    return 'syntax' if err.startswith('body:') else 'lean'
def visible(p,a,e,kind):
    ids=set(e['visible_in'])
    if kind=='full' and (e['lemma'] or {}).get('ok'):ids.add('L'+str(e['round'])+str(e['seat']))
    have={}
    for z in ['prefix']+([a] if a!='prefix' else []):
        for u in block(p,z)['events']:
            k='L'+str(u['round'])+str(u['seat'])
            if k in ids:
                v=u['lemma'];require(v and v['ok'],'negative visibility')
                have[k]=dict(id=k,decl_sha=v['decl_sha'],items=v['items'])
    require(set(have)==ids,'missing visible proof')
    return have
def run():
    require((ROOT/'DISPATCH_STOPPED').is_file(),'only after dispatch')
    qs=read(DATA/'plan.json')['body']['questions'];inventory=defaultdict(list)
    for (p,a,r,i),e in events_by_index():
        for k in ('full','lemma'):
            c=category(e,k)
            if not c:continue
            stratum=(phase(a),core(a),qs[p]['domain'],k,c)
            inventory[stratum].append((p,a,r,i,k))
    sampled=[]
    past={tuple(y['job']) for y in rows(LOG/'lean_exceptions.jsonl') if y['error']=='TimeoutError'} if (LOG/'lean_exceptions.jsonl').exists() else set()
    past.update(tuple(x['job']) for x in rows(LOG/'lean_jobs.jsonl') if seconds(x['begin'],x['end'])>=140)
    for st,g in sorted(inventory.items()):
        n=min(len(g),1+len(g)//45,4)
        test=set(sorted(g,key=lambda x:sha(['main-step5-failure-audit-v1',x]))[:n])
        test.update(z for z in g if z[:4] in past)
        for slot in sorted(test):
            sampled.append(dict(stratum=list(st),n=len(g),sample=len(test),slot=list(slot),prior_timeout=slot[:4] in past))
    put(AUDIT/'failure_strata.json',sampled,locked=True)
    c=dbopen();output=[]
    # Per-sample append-only receipts allow large resource cases to resume without
    # losing independent failures. Bind to both original bytes and replay code.
    journal=AUDIT/'negative_evidence.jsonl'
    memo=rows(journal) if journal.exists() else []
    require(len(memo)<=len(sampled),'extra sample records')
    env_sha=sha({name:fhash(ROOT/name) for name in ('src/negative.py','src/verifier.py','src/verify_tuples.py','src/replay.py','src/timeout_diagnostic.py','lean_env/WorkerExact.lean')})
    limited_keys={tuple(x['job']+['lemma' if x['side'] else 'full']):x for x in rows(LOG/'longtimeouts.jsonl')} if (LOG/'longtimeouts.jsonl').exists() else {}
    with NegativeWorker() as w:
        for t in sampled:
            if t['prior_timeout']:signal('prior timeout, extended recheck',t['slot'])
            p,a,r,i,k=t['slot'];q=qs[p]
            ev=read(folder(p,a)/f'{r}.json')['body']['events'][i-1]
            v=ev[k];kind=t['stratum'][-1]
            answer=json.loads(c.execute("select answer from seats where status='ok' and p=? and arm=? and r=? and i=?",(p,a,r,i)).fetchone()[0])
            part=parse(answer['content']);main=part['proof'] if k=='full' else part['justify']
            started=utctime();j=None;src_key=None
            if kind not in ('empty','identical'):
                side=('L'+str(r)+str(i),part['fact']) if k=='lemma' else None
                vis=visible(p,a,ev,k)
                try:j=prepare(q,main,vis,side)
                except ValueError:require(kind=='safety','unexpected preparation failure')
                if j is not None:src_key=sha(source(j))
            if tuple(t['slot']) in limited_keys:
                lim=limited_keys[tuple(t['slot'])]
                require(lim['prepared']==sha(j) and lim['source']==src_key,'resource case input changed')
            bound=sha([t,env_sha,v,sha(answer['content']),q['decl_sha'],j])
            if len(output)<len(memo):
                old=memo[len(output)]
                require(old['binding']==bound and old['sha']==sha(old['record']) and old['record']['slot']==t['slot'],'different offline input')
                output.append(old['record']);continue
            if kind=='empty':
                require(not main,'empty mismatch');method='last-marker';x={'ok':False,'error':'no PROOF submitted'}
            elif kind=='identical':
                require(''.join(part['fact'].split())==''.join(q['goal'].split()),'statement mismatch')
                method='equal-goal';x={'ok':False,'error':'identical to target'}
            else:
                if not w.proc:w.start()
                pid=w.proc.pid
                try:x=w.verify(q,main,vis,side)
                except TimeoutError:
                    require(t['prior_timeout'],'unexpected local worker timeout')
                    x=dict(ok=False,error='Lean verification timed out after 900 seconds')
                method='safety-filter' if x.get('error','').startswith('safety:') else 'fresh-lean'
            record=dict(**t,method=method,reply_sha=sha(answer['content']),accepted=x['ok'],same_error=v['error']==x.get('error'),original=sha(v['error']),new=sha(x.get('error','')))
            record.update(source_sha=src_key,start=started,finish=utctime(),pid=pid if method=='fresh-lean' else None)
            append(journal,dict(binding=bound,record=record,sha=sha(record)))
            output.append(record)
            if len(output)%150==0:signal('negative checks',len(output),len(sampled))
    c.close()
    put(AUDIT/'failure_recheck.json',output)
    counts=dict(prior_timeout=sum(x['prior_timeout'] for x in output),recheck_timeout=sum(x['new']==sha('Lean verification timed out after 900 seconds') for x in output),total=sum(len(v) for v in inventory.values()),strata=len(inventory),sampled=len(sampled),unexpected_success=sum(x['accepted'] for x in output),
        methods=dict(Counter(x['method'] for x in output)),same_error=sum(x['same_error'] for x in output))
    limited=[]
    for item in rows(LOG/'longtimeouts.jsonl') if (LOG/'longtimeouts.jsonl').exists() else []:
        key=item['job']+['lemma' if item['side'] else 'full']
        rr=[y for y in output if y['slot']==key]
        require(len(rr)==1 and not rr[0]['accepted'],'missing resource audit')
        limited.append(dict(job=key,online_sha=item['prepared'],same_diagnostic=rr[0]['same_error'],accepted=rr[0]['accepted']))
    counts['limited_items']=limited;counts['evidence_sha']=fhash(journal);counts['review_code']=env_sha
    put(AUDIT/'negative.json',counts);signal('failure review',counts)
    require(not counts['unexpected_success'],'unexpected pass')
def combine():
    z=read(AUDIT/'kernel.json');neg=read(AUDIT/'negative.json')
    require(neg['unexpected_success']==0 and z['accepted']==z['claims']==z['strict_type_matches']==z['kernel_equivalent']==z['declaration_hash_matches'],'Layer3')
    put(ANA/'MainStep5Audit.json',dict(status='PASS',**z,negative=neg))
if __name__=='__main__':combine() if '--combine' in sys.argv else run()
