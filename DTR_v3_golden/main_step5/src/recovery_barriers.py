"""Evidence-preserving partial checks after the log paths vanished.
This code has no account, inference, reply synthesis or dispatcher access.
It cannot issue a Gate. It verifies stored declarations, request hashes, and frozen transitions.
"""
from common import *
import copy, re, replay
from isolation import check_old
OUT=ROOT/'recovery_22482'
DR=OUT/'audit'
def getcode(v,q):
    # Recover a Lean tactic from an already elaborated declaration stored in the event.
    # This is not the original response. Check it against the exact stored source digest.
    pattern=r'\(@DtrLemma([1-5][1-4])'+re.escape(''.join(' '+a for a in q['args']))+r'\)'
    return re.sub(pattern,lambda m:'L'+m.group(1),v['items'][-1]['body'])
def verify():
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'not an interrupted run')
    require(fhash(ROOT/'SHA256SUMS')=='03b38cced2fa52f213b7fe8290a67e55496a034b920f084f13fd53bb92c7d893','interim index')
    OUT.mkdir(exist_ok=True);DR.mkdir(exist_ok=True)
    hashes={line.split('  ',1)[1]:line[:64] for line in (ROOT/'SHA256SUMS').read_text().splitlines()}
    for fn in ['analysis/calls.csv','analysis/BillingAudit.json','analysis/DualStatistics.json','analysis/MainStep5Audit.json','data/plan.json','data/selection.json','audit/primary_scope.json']:
        require(fhash(ROOT/fn)==hashes[fn],'interim integrity')
    for fn,h in hashes.items():
        if fn.startswith('data/'):require(fhash(ROOT/fn)==h,'initial block integrity')
    plan=read(DATA/'plan.json');sel=selection();qs=plan['body']['questions']
    require(len(qs)==320 and sha(plan['body'])==plan['sha'] and plan['body']['template']==sha(replay.SYSTEM),'precommit or partition')
    for name,h in plan['body']['sources'].items():require(fhash(ROOT/name)==h,'implementation changed')
    prior=defaultdict(list);success={}
    for t in csvrows(ANA/'calls.csv'):
        k=t['p'],t['arm'],int(t['r']),int(t['seat'])
        prior[k].append(t)
        if int(t['valid']):
            require(k not in success,'two successes')
            success[k]=t
    require(len(success)==22214,'old coverage')
    jobs=[];out=Counter();frames={};coverage=[];absent=[];bound=[];complete=[];strata=Counter()
    for p,a in all_experiments():
        prefix=a=='prefix';q=qs[p]
        require(sha(replay.decl(q))==q['decl_sha'] and p in qs,'declaration drift')
        if prefix:
            clear=[];priv=[replay.blank() for _ in S];frozen=[];origin=None
        else:
            clear=sorted(sel['allocation'][p]['mask_order'][:int(a[-1])])
            priv=[replay.blank() if i in clear else copy.deepcopy(v) for i,v in enumerate(frames[p]['priv'],1)]
            frozen=copy.deepcopy(frames[p]['board']);origin=sha(frames[p])
        board=[];barriers=[];events=[];missing=False
        for r in ([1,2] if prefix else [3,4,5]):
            path=folder(p,a)/f'{r}.json'
            if not path.exists():
                missing=True
                for i in S:absent.append(dict(p=p,arm=a,r=r,seat=i,prior_22214=bool((p,a,r,i) in success)))
                continue
            require(not missing,'missing prerequisite')
            e=read(path);b=e['body'];out['rounds']+=1
            require(sha(b)==e['sha'] and len(b['events'])==len(b['board'])==len(b['priv'])==4,'barrier hash')
            requests=[]
            for i in S:
                k=p,a,r,i;act=b['events'][i-1];state=b['priv'][i-1];card=b['board'][i-1]
                require(act['seat']==i and act['round']==r and act['role']==q['assignment']['roles'][i-1],'routing')
                require(act['private_sha']==sha(state) and act['card_sha']==sha(card) and card['seat']==i,'state binding')
                old=board if prefix else frozen
                live=[c for c in board if c['seat']!=i] if a.split('_')[-1].startswith('on') and r>3 else []
                msg,vis,pub=replay.request(q,r,i,priv[i-1],old,live,a.startswith('rep_'))
                req=sha(msg);requests.append(req)
                require(req==act['req_sha'] and sorted(vis)==act['visible_in'] and sorted(pub)==act['public_in'],'request reconstruction')
                require(act['peer_cards']==(3 if r==2 else len(live)),'card count')
                if a.split('_')[-1].startswith('off'):
                    require(not live and not any(int(t[1])>2 and int(t[2])!=i for t in vis),'new off input')
                    require('\nNew messages from other seats\nempty\nVerified facts of your own (local proofs)\n' in msg['messages'][1]['content'],'unexpected peer information')
                    out['off_seats']+=1
                if r==3 and i in clear:require(priv[i-1]==replay.blank(),'mask')
                if k in prior:
                    tokens=sum(replay.nt(x['content']) for x in msg['messages'])
                    for t in prior[k]:
                        require(req==t['request_sha'] and int(t['cl100k_input'])==tokens,'hash vs exported ledger')
                        out['request_hashes_vs_calls']+=1
                tag=f'{p}.{a}.{r}{i}'
                if act['lemma'] and act['lemma']['ok']:
                    lem=act['lemma'];replay.audit_positive(tag+'.lemma',q,lem,act['lemma_goal'],getcode(lem,q),vis,True,jobs)
                    name=f'L{r}{i}';new=state['own'][name]
                    require(new['items']==lem['items'] and new['decl_sha']==q['decl_sha'] and new['source_sha']==lem['source_sha'],'lemma history')
                    vis[name]=new
                v=act['full'];require(v['ok']==act['verified'],'score mismatch')
                if v['ok']:replay.audit_positive(tag+'.full',q,v,q['goal'],getcode(v,q),vis,False,jobs)
                out['events']+=1
                if k in success:out['effective_in_export']+=1
                coverage.append(dict(p=p,arm=a,r=r,seat=i,req_sha=req,content_hash=act['reply_sha'],prior_id=success.get(k,{}).get('id',''),full=act['verified']))
            require(b['meta']==dict(p=p,branch=a,round=r,origin=origin,requests=requests,private_in=sha(priv),board_in=sha(board),frozen_in=sha(frozen),reset=clear),'frozen context')
            priv=b['priv'];board=b['board'];events.extend(b['events'])
            barriers.append(dict(round=r,sha=sha(b),board_sha=sha(board),private_sha=sha(priv),requests=requests))
        if missing:continue
        solved=any(v['verified'] for v in events)
        if prefix:
            st=dict(q=q,priv=priv,board=board,events_sha=sha(events),barrier_sha=sha(barriers),solved=solved,template_sha=sha(replay.SYSTEM),options=dict(effort='low',max_tokens=4096,temperature=0.2,seed=True,format=3))
            frames[p]=st;origin=sha(st)
            require(origin==sel['origins'][p] and read(DATA/'frozen'/(p+'.json'))==dict(sha=origin,body=st),'frozen snapshot')
        doc=dict(p=p,arm=a,origin=origin,barriers=barriers,reset=clear,solved=solved,events=events,decl_sha=q['decl_sha'])
        require(doc==block(p,a),'incomplete arm record')
        complete.append((p,a))
        strata[phase(a)]+=1
    require(len(frames)==320 and strata['main']==1500 and len(coverage)+len(absent)==22720,'coverage')
    require(out['effective_in_export']==22214 and out['request_hashes_vs_calls']==22312,'old export')
    prim=[j for j in jobs if not j['case']['tag'].split('.')[1].startswith('rep_')]
    require(sha(prim)==read(AUDIT/'primary_scope.json')['primary_digest'],'changed positive payloads')
    table(OUT/'saved_seats.csv',coverage);table(OUT/'no_complete_round.csv',absent)
    (DR/'clean_jobs.jsonl').write_text(''.join(canonical(x)+'\n' for x in jobs))
    omitted=sum(1 for p in sel['repeated'] if not all((p,a) in complete for a in sel['allocation'][p]['repeat']))
    put(DR/'replay.json',dict(status='PARTIAL_NO_ORIGINAL_LEDGER',**dict(out),rounds_without_payload=len(absent)//4,missing_seat_events=len(absent),
        positive_candidates=len(jobs),primary_positives=len(prim),repeats_with_all_arms=18-omitted,complete= dict(strata),old_metadata=check_old(),actuated=0,gate=False,
        limitations=['No raw HTTP response archive. Hash reconstruction checked against saved committed barriers and interim call export only.',
                     'The absence of a round does not imply the requests were never sent. Never dispatch from this list.']),locked=True)
    print('surviving records',dict(out),'positive certificates',len(jobs),'primary digest matches','rounds not committed',len(absent)//4)
if __name__=='__main__':verify()

