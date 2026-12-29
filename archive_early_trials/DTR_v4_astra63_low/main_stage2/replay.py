"""Read-only L1 reconstruction from plan, prompts, raw responses and historical Lean reports."""
from common import *
from collections import Counter,defaultdict
from protocol import (configure,template,ROLES,SMOKE,parse,suspicious,public_tip,blind,clip,
                      tactics,errsig,SECTIONS,LABELS)
from verifier import declaration,category,prepare,source,AX,REF
from independent_design import independent_enrollment
import textwrap

def fail(test,key,what):
    require(test,'L1 '+key+' · '+what)

def parse_again(raw):
    clean=re.sub(r'(?im)^[ \t]*\x60{3}(?:lean4?|text)?[ \t]*$','',raw).strip()
    rx=re.compile(r'^[ \t]*(?:\*\*)?(TIP|NOTE|FACT|JUSTIFY|PROOF)(?:\*\*)?[ \t]*(?:[:：](?:\*\*)?[ \t]*|(?:\r?\n|$))',re.I|re.M)
    marks=list(rx.finditer(clean))
    names=['TIP','NOTE','FACT','JUSTIFY','PROOF']
    fields={n.lower():'' for n in names}
    for j,m in enumerate(marks):
        stop=marks[j+1].start() if j+1<len(marks) else len(clean)
        fields[m[1].lower()]=textwrap.dedent(clean[m.end():stop]).strip()
    good=[m[1] for m in marks]==names and all(fields.values())
    for k in ('proof','justify'):
        body=re.sub(r'^[ \t]*(?::=\s*)?by(?=\s|$)[ \t]*(?:\r?\n)?','',fields[k],count=1)
        fields[k]=textwrap.dedent(body).strip('\n')
    for k in ('proof','justify','fact'):
        if fields[k].upper() in ('NONE','N/A','-'):fields[k]=''
    fields.update(compliant=good,markers=[m[1].upper() for m in marks])
    return fields

def zero():
    return {'own':{},'last':'','note':'','diag':'','errors':[]}

def display(card):
    base=f"Seat {card['seat']}\n"
    for ref,f in card['facts'].items():base+=f"{ref} : {f['goal']} [verified]\n"
    return base+'Tip (unchecked): '+card['tip']

def prompt_from_history(q,b,a,r,i,slot,old,peers,private,origin,parent,clear):
    me=private[i-1]
    pub={k:v for card in old+peers for k,v in card['facts'].items()}
    visible={**me['own'],**pub}
    local='\n'.join(f"{k} : {v['goal']}" for k,v in sorted(me['own'].items()) if k not in pub)
    def show(board):
        return '\n\n'.join(map(display,board)) or 'empty'
    role=q['assignment']['roles'][i-1]
    fid=f'L{r}{i}'
    intention='It stays private.' if r in (1,5) else 'Intended for sharing. Justify independently of private lemmas.'
    lines=['Target']+([q['opens']] if q['opens'] else [])+[declaration(q),
        f'Seat {i}, round {r} of 5. {ROLES[role-1]} Adapt if needed.',
        'Old public board',show(old),'New messages from other seats',show(peers),
        'Verified facts of your own (local proofs)',local or 'empty','Private note',me['note'] or 'empty',
        'Last own attempt',me['last'] or 'empty','Private Lean feedback',me['diag'] or 'empty',
        f'Your new FACT id is {fid}. {intention} Give a useful partial result if possible even when the full goal is hard. '
        'Budget your reasoning. Produce lean code now. TIP is public. Give only a strategy or warning. '
        'Keep private facts, their IDs, proof scripts and private feedback out of TIP. Do not paraphrase a private FACT in TIP.']
    text=BAN+template(OPTIONS)+'\n\n'+'\n'.join(lines)
    meta=dict(kind='seat',question=q['id'],block=b,arm=a,round=r,seat=i,slot=slot['slot'] if slot else None,
        role=role,target=q['decl_sha'],type_hash=q['type_hash'],snapshot=origin,parent=parent,clear=clear,
        visible={k:[q['id'],'prefix' if v['round']<=2 else b,k,v['exact_decl']] for k,v in visible.items()},
        public=sorted(pub),old_cards=list(map(sha,old)),private=sha(me),new_cards=list(map(sha,peers)),
        new_peers=[x['seat'] for x in peers],unit='Unicode characters',input_local=len(text))
    return text,meta,visible,set(pub)

def check_claim(q,body,visible,side,claim,k):
    fail(isinstance(claim,dict) and type(claim.get('ok'))==bool,k,'missing Lean record')
    if not claim['ok']:return
    job=prepare(q,body,visible,side)
    items=job['items']
    leaf=items[-1]
    sig="theorem "+leaf['name']+" "+leaf['binders']+" : "+leaf['goal']+" := by"
    fail(claim['items']==items and claim['source_sha']==sha(source(job)) and
        claim['exact_decl']==sha(sig) and claim['decl_sha']==q['decl_sha'],k,'wrapped declaration')
    fail([x['name'] for x in claim['proofs']]==[x['name'] for x in items] and
        all(set(x['axioms'])<=AX for x in claim['proofs']),k,'kernel manifest')
    last=claim['proofs'][-1]
    semantic=['L'+ref[8:] for ref in last['deps']]
    fail(set(semantic)<=set(visible) and semantic==claim['semantic'] and set(claim['lexical'])<=set(visible),k,'invisible dependency')
    fail(claim['direct']==(sorted(set(semantic+claim['lexical'])) if side else semantic),k,'direct dependency')
    if not side:fail(last['type_hash']==q['type_hash'] and sha(sig)==q['decl_sha'],k,'goal type')

def rebuild(q,req,rc,prior,prev,raw,sim):
    k=rc['key']
    text,m,vis,pub=req
    d=parse_again(rc['text'])
    fail(d==parse(rc['text']),k,'parser divergence')
    i=m['seat'];r=m['round'];fid=f'L{r}{i}'
    l=raw['lemma'];v=raw['full'];own=dict(prior['own'])
    qualify=bool(d['fact'] and d['justify'])
    fail(qualify==(l is not None),k,'FACT submission')
    if qualify:check_claim(q,d['justify'],vis,(fid,d['fact']),l,k)
    fact=None
    if l and l['ok']:
        fail(not suspicious(d['fact']) and ''.join(d['fact'].split())!=''.join(q['goal'].split()),k,'invalid FACT')
        fact=dict(id=fid,round=r,seat=i,goal=d['fact'],decl_sha=q['decl_sha'],items=l['items'],
            share=r in (2,3,4) and set(l['direct'])<=pub,source_sha=l['source_sha'],
            exact_decl=l['exact_decl'],semantic=l['semantic'],direct=l['direct'])
        own[fid]=fact
        vis={**vis,fid:fact}
    if d['proof']:check_claim(q,d['proof'],vis,None,v,k)
    else:fail(v==dict(ok=False,error='no PROOF submitted'),k,'empty action')
    label=errsig(v.get('error'),d['proof'])
    new=dict(note=clip(d['note'],160),last=clip(d['proof'] or d['justify'],380),own=own,errors=prior['errors']+[label],
        diag=clip('FACT: '+('verified' if fact else l['error'] if l else 'none')+'\nPROOF: '+('verified' if v['ok'] else v['error']),225))
    share=bool(fact and fact['share'])
    tip=re.sub(r'\bL[1-6][1-4]\b',lambda mc:mc[0] if mc[0] in pub or (mc[0]==fid and share) else '(private)',d['tip'])
    public,policy=public_tip(dict(tip=tip,lemma_goal=d['fact'],shared=share),new)
    risky=suspicious(rc['text'])
    if risky:
        public='';policy='quarantine';new['own']=dict(prior['own']);share=False
    for field in ('note','diag','last'):new[field]='' if risky else blind(new[field])
    card=dict(seat=i,facts={fid:fact} if share else (prev['facts'] if prev else {}),tip='')
    card['tip']=public[:max(0,446-len(display(card)))].strip()
    fail(len(display(card))<=448 and not suspicious(display(card)),k,'public leak')
    action=[re.sub(r'\s+',' ',d[key].strip()) for key in ('fact','justify','proof')]
    expected=dict(**m,markers=d['markers'],req_sha=rc['request_sha'],action=sha(action),reply_sha=sha(rc['text']),
        public_in=sorted(pub),visible_in=sorted(req[2]),has_action=any(action),tactics=tactics(d['proof']),tip=tip,
        error=label,lemma=l,lemma_goal=d['fact'],shared=share,full=v,verified=v['ok'],finish=rc['finish_reasons'],
        attempted=bool(d['proof']),quarantined=risky,kept_previous=bool(prev and prev['facts'] and not share),
        full_class=category(v),lemma_class=category(l),tip_policy=policy,card_n=len(display(card)),card_sha=sha(card),
        private_sha=sha(new),attempt=k,usage=rc['usage'],output_local=len(rc['text']),tool_count=0,parsed_sha=sha(d),
        five_tag=d['compliant'],truncated=rc['truncated'],truncated_source=rc['truncated_source'],elapsed_ns=rc['elapsed_ns'])
    fail(expected==raw,k,'event fields '+','.join(j for j in expected if raw.get(j)!=expected[j]))
    return [expected,new,card]

def affected(ledger,k):
    """Conservative descendant set when the parent cannot be trusted."""
    if k not in ledger.requests:return list(ledger.order)
    meta=ledger.requests[k]['identity']['meta']
    if meta['kind']!='seat' or meta['block']=='prefix':return list(ledger.order)
    return [name for name,r in ledger.requests.items() if
            all(r['identity']['meta'].get(j)==meta[j] for j in ('question','block','arm')) and
            r['identity']['meta']['round']>=meta['round']]

def reconstruct(e,scope='partial',jobs=None):
    from engine import lock_c
    from plan import screen_history,lock_b
    s=e.s; ledger=e.ledger; p=e.plan
    require(scope in ('partial','wave1','wave2','final'),'bad audit scope')
    complete=scope!='partial'
    seen=set();checked=set();gates=set();rounds=set();snapshots=set();stats=Counter()
    first={};blocks=Counter()
    def validate(k,req):
        d=ledger.requests[k]['identity']
        fail(d['prompt']==req[0] and d['prompt_sha']==sha(req[0]) and d['meta']==req[1],k,'request reconstruction')
        fail(d['argv']==argv(req[1]['kind']=='heartbeat') and not LABELS.search(req[0]),k,'flags or labels')
        fail(k not in seen,k,'multiple use')
        seen.add(k)
    for k in ledger.order:
        m=ledger.requests[k]['identity']['meta']
        rc=ledger.receipts[k]
        fail(not rc['unknown'] and not rc['tool_count'] and not rc['drift'],k,'event gate')
        if m['kind']=='seat':continue
        fail(m['kind'] in ('heartbeat','smoke'),k,'unexpected auxiliary')
        validate(k,(PING if m['kind']=='heartbeat' else SMOKE,dict(kind=m['kind'])))
        fail(rc['ok'],k,'auxiliary delivery')
        if m['kind']=='heartbeat':
            fail(rc['text'].strip()=='OK',k,'heartbeat body')
        else:
            fields=parse_again(rc['text'])
            fail(k in ledger.checks and ledger.checks[k]['body']['item']['ok'] and fields['compliant'] and
                 not fields['fact'] and not fields['justify'],k,'smoke evidence')
            checked.add(k)

    def lane(qid,b,a,slot,min_time):
        q=e.qs[qid];prev=[];c0=[];parent=None;origin=None
        clear=[];priv=[zero() for _ in SEATS]
        if b!='prefix':
            f=e.snaps[qid]
            origin=parent=f['sha'];c0=f['body']['board']
            clear=slot['order'][:int(a[-1])]
            priv=[zero() if j in clear else v for j,v in enumerate(f['body']['private'],1)]
            fail(not f['body']['solved'],qid,'solved prefix')
        history=[]
        for r in ((1,2) if b=='prefix' else (3,4,5)):
            label=rid(qid,b,a,r)
            g='state/barriers/'+label+'.json'
            zf='rounds/'+label+'.json'
            if not s.has(g):
                fail(not complete and not s.has(zf),label,'missing input gate')
                return None
            gates.add(g)
            frozen=s.get(g)
            order=slot['queues'][b]['seats'][str(r)] if slot else list(SEATS)
            fail(frozen['prepared']>=min_time and frozen['parent']==parent and frozen['origin']==origin and frozen['order']==order,label,'gate timeline')
            items=[];checks=[];earliest=frozen['prepared']
            for i in SEATS:
                old=prev if b=='prefix' else c0
                peers=[c for c in prev if c['seat']!=i] if r>3 and a.startswith('on') else []
                req=prompt_from_history(q,b,a,r,i,slot,old,peers,priv,origin,parent,clear)
                ids=req[2]
                fail(not any(suspicious(v['goal']) for v in ids.values()) and not suspicious(declaration(q)) and
                    not any(suspicious(priv[i-1][field]) for field in ('last','note','diag')),label,'forbidden memory')
                fail(sha(list(req[:2]))==frozen['inputs'][str(i)],label,'frozen request '+str(i))
                if r==3:
                    token=(qid,i,a[-1])
                    fail(first.setdefault(token,req[0])==req[0],label,'different first prompt')
                name=key(qid,b,a,r,i)
                attempts=ledger.by_name.get(name,[])
                for k in attempts:
                    validate(k,req)
                    fail(ledger.receipts[k]['started']>=frozen['prepared'],k,'sent before barrier')
                if not attempts or attempts[-1] not in ledger.checks:
                    fail(not complete and not s.has(zf),name,'unverified seat')
                    continue
                k=attempts[-1];rc=ledger.receipts[k]
                x=ledger.checks[k];h=x['body']
                fail(rc['ok'] and rc['ended']<=h['lean_started']<=h['verified_at'],k,'verification before response')
                checked.add(k)
                raw=h['item'][0]
                new=rebuild(q,req,rc,priv[i-1],prev[i-1] if prev else None,raw,s.synthetic)
                fail(new==h['item'],k,'private or card')
                stats.update(dict(seats=1,compliant=int(raw['five_tag']),quarantined=int(raw['quarantined']),
                                  new_peer_positions=len(peers),off_peer_positions=len(peers) if a.startswith('off') else 0))
                blocks[(b,a)]+=1
                if jobs is not None:jobs.append((q,req,rc,priv[i-1],prev[i-1] if prev else None,raw))
                items.append(new);checks.append(x['sha'])
                earliest=max(earliest,h['verified_at'])
            if not s.has(zf):
                fail(not complete,label,'uncommitted round')
                return None
            rounds.add(zf)
            z=check_sha(s.get(zf),label)
            fail(len(items)==4 and z['barrier']>=earliest,label,'barrier incomplete')
            priv=[u[1] for u in items];prev=[u[2] for u in items]
            want=dict(question=qid,block=b,arm=a,round=r,parent=parent,origin=origin,events=[u[0] for u in items],
                private=priv,board=prev,barrier=z['barrier'],prepared=frozen['prepared'],checks=checks)
            fail(z==want,label,'committed board or round drift')
            min_time=z['barrier']
            history.append(want);parent=sha(want)
        if b=='prefix':
            if qid not in e.snaps:
                fail(not complete,qid,'missing snapshot')
                return None
            snapshots.add(qid)
            expected=dict(question=qid,target=q['decl_sha'],type_hash=q['type_hash'],roles=q['assignment']['roles'],
                private=priv,board=prev,history=list(map(sha,history)),event_hashes=[list(map(sha,z['events'])) for z in history],
                solved=any(entry['full']['ok'] for z in history for entry in z['events']))
            fail(e.snaps[qid]==sealed(expected),qid,'snapshot or solved flag')
        return min_time

    done,batches,pending,_,_=screen_history(p['index'],p['slots'],e.snaps)
    after=''
    for group in batches+([pending] if pending and not e.b else []):
        ends=[]
        for q in group:
            t=lane(q,'prefix','prefix',None,after)
            if t:ends.append(t)
        if ends:after=max(ends)
    if e.b:
        fail(e.b==lock_b(p,e.snaps),'B','registration')
        rows=e.b['body']['enrolled']
        fail(s.has('locks/B_enrollment.json') and s.get('locks/B_enrollment.json')==rows,'B','public enrollment')
        groups,assignment=independent_enrollment(p,done)
        fail(groups==batches and [assignment[i] for i in range(1,73)]==[x['id'] for x in rows],'B','recomputed selection')
        fail(len(set(x['id'] for x in rows if x['repeat']))==12,'B','repeat sampling')
        for phase,block in ((1,'primary'),(2,'primary'),(2,'repeat')):
            if phase==2 and not e.c:continue
            if phase==2 and scope=='wave1':continue
            if phase==2 and block=='primary':
                after=max(after,e.samples[e.c['body']['sample_count']-1]['sample']['utc'])
            ends=[]
            applicable=[(slot,x) for slot,x in zip(p['slots'],rows) if
                (slot['wave']==phase if block=='primary' else slot['repeat'])]
            for slot,x in applicable:
                for a in slot['queues'][block]['arms']:
                    last=lane(x['id'],block,a,slot,after)
                    if last:ends.append(last)
            if block=='repeat' and ends:fail(primary_finished,'repeat','before primary completion')
            primary_finished=len(ends)==len(applicable)*10
            if ends:after=max(ends)
    if e.c:
        prior=e.samples[:e.c['body']['sample_count']]
        fail(e.c==lock_c(s,p,e.b,prior,ledger),'C','milestone')
    fail(seen==set(ledger.order),'calls','unexpected keys '+str(sorted(set(ledger.order)-seen)[:3]))
    fail(checked==set(ledger.checks),'checks','unregistered checks')
    fail(rounds==set(s.files('rounds/*.json')),'rounds','orphan rounds')
    fail(gates==set(s.files('state/barriers/*.json')),'barriers','orphan gates')
    fail(snapshots==set(e.snaps),'prefix','orphan snapshots')
    fail(stats['off_peer_positions']==0,'off','new peers')
    if complete:
        fail(bool(e.b and e.c) and len(done)==len(e.snaps),'milestones','missing locks')
        for a in ARMS:
            fail(blocks[('primary',a)]==(864 if scope in ('wave2','final') else 432) and
                blocks[('repeat',a)]==(144 if scope in ('wave2','final') else 0),a,'denominator')
        fail(stats['seats']==8*len(done)+(10080 if scope in ('wave2','final') else 4320) and
            stats['new_peer_positions']==24*5*(84 if scope in ('wave2','final') else 36),'seats','conservation')
    return dict(denominator=len(seen),passed=len(seen),anomalies=0,unknown=0,coverage=p.get('coverage','synthetic'),
        all_jsonl=len(seen),tools=0,probes=0,detected_leaks=0,illegal_reuse=0,screened=len(snapshots),
        prefix_cohorts=dict(Counter(q[:3] for q in snapshots)),rounds=len(rounds),first_prompt_groups=len(first),**dict(stats))

def pre_resume(e):
    from cost_audit import audit_costs
    reconstruct(e)
    audit_costs(e)
