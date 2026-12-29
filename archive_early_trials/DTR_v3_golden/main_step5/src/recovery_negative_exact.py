"""Secondary exact-text check of every byte-recovered case in the original partial failure sample.
The original 422 selection and its comparison journal stay intact, including differences.
"""
from recovery_content import *
from recovery_negative import NegativeWorker,category
def run():
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'state')
    partial=read(OUT/'NegativeAuditPartial.json');source=read(OUT/'ContentPartial.json')
    require(partial['journal']==fhash(DR/'failure_journal.jsonl') and source['evidence']==fhash(OUT/'exact_content_index.csv'),'source drift')
    keys={(r['p'],r['arm'],int(r['r']),int(r['i'])) for r in csvrows(OUT/'exact_content_index.csv')}
    qmap=read(DATA/'plan.json')['body']['questions']
    journal=DR/'exact_failures.jsonl';saved=rows(journal) if journal.exists() else []
    schedule=[row for row in rows(DR/'failure_journal.jsonl') if tuple(row['slot'][:4]) in keys]
    schedule.sort(key=lambda v:v['same_error'])
    require(len(schedule)==source['sample_with_exact_original_text'] and sum(not t['same_error'] for t in schedule)==3,'stratum count')
    with NegativeWorker() as w:
        for idx,t in enumerate(schedule):
            p,a,r,i,k=t['slot'];q=qmap[p]
            rd=read(folder(p,a)/f'{r}.json')['body'];ev=rd['events'][i-1];mem=rd['priv'][i-1]
            text,fmt=exact(ev,mem,q)
            require(sha(text)==ev['reply_sha'],'content mismatch')
            parts=replay.parse(text);body=parts['proof' if k=='full' else 'justify']
            seal=sha([t['slot'],t['binding'],q['decl_sha'],ev['reply_sha'],body,ev['visible_in']])
            if idx<len(saved):
                require(saved[idx]['seal']==seal,'stale exact failure');continue
            c=category(ev,k);mode='lean';start=utctime()
            if c=='empty':
                require(not body,'nonempty proof');mode='empty';res=dict(ok=False,error='no PROOF submitted')
            elif c=='identical':
                require(''.join(q['goal'].split())==''.join(ev['lemma_goal'].split()),'goal');mode='identical';res=dict(ok=False,error='identical to target')
            else:
                keys0=set(ev['visible_in']);deps={}
                if k=='full' and (ev['lemma'] or {}).get('ok'):keys0.add(f'L{r}{i}')
                for key in keys0:
                    u,v=int(key[1]),int(key[2]);arm='prefix' if u<3 else a
                    node=read(folder(p,arm)/f'{u}.json')['body']['events'][v-1]['lemma']
                    require(node['decl_sha']==q['decl_sha'] and node['ok'],'dependency')
                    deps[key]=dict(id=key,decl_sha=node['decl_sha'],items=node['items'])
                side=(f'L{r}{i}',parts['fact']) if k=='lemma' else None
                if not w.proc:w.start()
                try:res=w.verify(q,body,deps,side)
                except TimeoutError:res={'ok':False,'error':'timeout'};mode='timeout'
                if res.get('error','').startswith('safety:'):mode='filter'
            location=None
            if not t['same_error']:
                native=ev[k]['error']
                before=next(([u,v] for u in range(1,50) for v in range(0,25) if sha(f'body: <input>:{u}:{v}: expected end of input')==t['error']),None)
                require(before and re.fullmatch(r'body: <input>:\d+:\d+: expected end of input',native) and body.strip()==mem['last'],'diagnostic investigation')
                location=dict(approx=before,original=[int(z) for z in re.findall(r'\d+',native)],leading_spaces=len(body)-len(body.lstrip(' ')))
            append(journal,dict(slot=t['slot'],seal=seal,method=mode,accepted=res['ok'],original=t['original_error'],
                same_error=res.get('error')==ev[k].get('error'),diagnostic=sha(res.get('error','')),coordinates=location,begin=start,end=utctime()))
            if (idx+1)%100==0:signal('exact failed submissions rechecked',idx+1)
    result=rows(journal)
    require(len(result)==len(schedule),'short recheck')
    report=dict(status='PARTIAL',gate=False,selected=len(result),methods=dict(Counter(t['method'] for t in result)),
        accepted=sum(t['accepted'] for t in result),identical_diagnostics=sum(t['same_error'] for t in result),
        investigated=[dict(slot=t['slot'],location=t['coordinates'],diagnosis_matches=t['same_error']) for t in result if t['coordinates']],
        journal=fhash(journal),other_normalized_only=partial['selected']-len(result))
    put(OUT/'ExactFailureRecheck.json',report)
    print('Exact rejections',report['selected'],'accepted',report['accepted'],'error matches',report['identical_diagnostics'])
if __name__=='__main__':run()
