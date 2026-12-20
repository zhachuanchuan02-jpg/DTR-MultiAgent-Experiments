"""Offline reconstruction from raw assistant replies and receipts. No online engine imports."""
from base import *
import tiktoken,sqlite3,textwrap,copy,collections,itertools,math,sys
os.environ['TIKTOKEN_CACHE_DIR']=str(ROOT/'work/tokenizer')
tok=tiktoken.get_encoding('cl100k_base')
def trim(s,n):return tok.decode(tok.encode_ordinary(s)[:n]).strip()
def nt(s):return len(tok.encode_ordinary(s))
SYSTEM="""You are one of four independent Lean 4.33.1 solvers. Mathlib is imported; open scoped Real Nat Topology Polynomial BigOperators. Supply concise executable Lean tactics for the fixed target. Public tips are fallible. Only a listed lemma ID (e.g. L12) may be used as a LOCAL proof, without arguments, as in linarith [L12]. No sorry, admit, native_decide, commands, code fences, metavariables, invented names, search tools or long commentary. Never restate the theorem. Use these exact standalone markers ONCE each, in order. Provide only one final PROOF:
TIP
Public mathematical strategy, specific subgoal or warning for peers (1-4 sentences, no private IDs). If you use a peer's idea, start with From seat N.
NOTE
Short private progress record, e.g. what failed and what to try next.
FACT
Only the RAW Lean proposition on ONE line, e.g. x ^ 2 + y ^ 2 ≥ 2*x*y (no name, have, :=, markup or explanation). Quantify any variable local to the target inside FACT. Give a useful new fact in the target context or NONE. Do not repeat the goal, a hypothesis or a tautology.
JUSTIFY
Tactics only proving FACT after := by, or NONE. E.g. nlinarith [sq_nonneg (x-y)]. This is checked separately, even if the main attempt fails.
PROOF
Tactics only for the full original goal after := by (no leading by). Make PROOF independent of your unverified new FACT. Use only listed earlier verified IDs, never this round’s ID. Prioritize ending with complete executable code. Avoid redundant long proofs. No prose after the code."""
ROLES=['Try structural simplification and exact library lemmas.','Try algebraic reduction, inequalities or normalization.','Try constructive witnesses, cases or induction.','Try an alternative to the board, checking boundary cases.']
ARMS=['on0','on2','on4','off0','off2','off4'];S=(1,2,3,4)
RULES=' Give a useful partial result if possible even when the full goal is hard. Budget your reasoning. Produce lean code now. TIP is public. Give only a strategy or warning. Keep private facts, their IDs, proof scripts and private feedback out of TIP. Do not paraphrase a private FACT in TIP.'
AX={'propext','Classical.choice','Quot.sound'}
def blank():return {'own':{},'note':'','last':'','diag':'','errors':[]}
def parse(s):
    t=re.sub(r'(?im)^[ \t]*\x60{3}(?:lean4?|text)?[ \t]*$','',s).strip()
    markers=list(re.finditer(r'(?im)^[ \t]*(?:\*\*)?(TIP|NOTE|FACT|JUSTIFY|PROOF)(?:\*\*)?[ \t]*(?:[:：](?:\*\*)?[ \t]*|(?:\r?\n|$))',t))
    z=dict.fromkeys(['tip','note','fact','justify','proof'],'')
    for j,m in enumerate(markers):
        k=m.group(1).lower()
        z[k]=textwrap.dedent(t[m.end():markers[j+1].start() if j+1<len(markers) else len(t)]).strip()
    for k in ('justify','proof'):
        v=re.sub(r'^by[ \n]','',z[k],count=1)
        z[k]=textwrap.dedent(v).strip('\n')
    for k in ('justify','proof','fact'):
        if z[k].upper() in ('NONE','N/A','-'):z[k]=''
    z['markers']=[m[1].upper() for m in markers]
    return z
def decl(q,name='DtrGoal',goal=None):
    return 'theorem '+name+' '+q['binders']+' : '+(q['goal'] if goal is None else goal)+' := by'
def render(c):
    t='Seat '+str(c['seat'])+'\n'
    for l,f in c['facts'].items():t+=l+' : '+f['goal']+' [verified]\n'
    return t+'Tip (unchecked): '+c['tip']
def request(q,r,i,seat,old,live):
    raw=decl(q)
    require(sha(raw)==q['decl_sha'],'changed target header')
    if q['opens']:raw=q['opens']+'\n'+raw
    def show(cs):return '\n\n'.join(map(render,cs)) or 'empty'
    local=seat['own'].copy()
    published={}
    for card in old+live:published.update(card['facts'])
    note='\n'.join(k+' : '+local[k]['goal'] for k in sorted(local) if k not in published)
    role=ROLES[q['assignment']['roles'][i-1]-1]
    rules='Intended for sharing. Justify independently of private lemmas.' if 2<=r<=4 else 'It stays private.'
    txt='\n'.join(['Target',raw,f'Seat {i}, round {r} of 5. {role} Adapt if needed.',
                   'Old public board',show(old),'New messages from other seats',show(live),
                   'Verified facts of your own (local proofs)',note or 'empty','Private note',seat['note'] or 'empty',
                   'Last own attempt',seat['last'] or 'empty','Private Lean feedback',seat['diag'] or 'empty',
                   f'Your new FACT id is L{r}{i}. '+rules+RULES])
    seed=int(sha(['DTR-V3-probe-common-v1',q['decl_sha'],r,i])[:7],16)
    return dict(model='step-5',temperature=0.2,reasoning_effort='low',max_tokens=4096,seed=seed,
                messages=[dict(role='system',content=SYSTEM),dict(role='user',content=txt)]),{**local,**published},set(published)
REF=re.compile(r'(?<![\w.])L([1-6][1-4])(?!\w)')
def rebuild(q,body,lemmas,name,goal):
    clean='\n'.join(row.partition('--')[0].rstrip() for row in body.expandtabs(2).splitlines()) if '\t' not in body else '\n'.join(row.partition('--')[0].rstrip() for row in body.replace('\t','  ').splitlines())
    clean=textwrap.dedent(clean).strip('\n')
    require(clean and not re.search(r'\b(?:sorry\w*|admit\w*|axiom\w*|unsafe|native_decide|nativeCompute|run_tac|elab|Dtr\w*)\b',body,re.I),'unsafe raw proof')
    prior={}
    def plug(m):
        k=m[0]
        require(k in lemmas and lemmas[k]['decl_sha']==q['decl_sha'],'unavailable proof')
        for a in lemmas[k]['items']:
            if a['name'] in prior:require(prior[a['name']]==a,'conflicting lemma')
            prior[a['name']]=a
        return '(@DtrLemma'+m[1]+''.join(' '+t for t in q['args'])+')'
    main=REF.sub(plug,clean)
    item=dict(name=name,binders=q['binders'],goal=goal,body=textwrap.indent(main,'  '))
    return [*prior.values(),item]
def audit_positive(tag,q,v,st,body,visible,is_side,jobs):
    name='DtrLemma'+tag.split('.')[-2] if is_side else 'DtrGoal'
    require(v['decl_sha']==q['decl_sha'] and v['exact_decl']==sha(decl(q,name,st)),'declaration mismatch '+tag)
    items=rebuild(q,body,visible,name,st)
    require(items==v['items'],'proof source mismatch '+tag)
    scope='open scoped Real Nat Topology Polynomial BigOperators\n'+q['opens']+'\n'
    verified='import Mathlib\nset_option autoImplicit false\nset_option maxHeartbeats 450000\nset_option maxRecDepth 2000\n'+scope
    code=''
    for z,proof in zip(items,v['proofs']):
        require(proof['name']==z['name'] and set(proof['axioms'])<=AX,'untrusted declaration')
        line=decl(q,z['name'],z['goal'])+'\n'+z['body']+'\n'
        code+=line
        verified+=line+'#print axioms '+z['name']+'\n'
    require(len(items)==len(v['proofs']) and sha(verified)==v['source_sha'],'source mismatch '+tag)
    if not is_side:require(v['proofs'][-1]['type_hash']==q['type_hash'],'locked type')
    semantic=['L'+x[len('DtrLemma'):] for x in v['proofs'][-1]['deps']]
    use=sorted(set(semantic)|{m[0] for m in REF.finditer(body)}) if is_side else semantic
    require(v['semantic']==semantic and v['direct']==use,'dependency release drift')
    spec=('∀ '+q['binders']+', ' if q['binders'] else '')+'('+st+')'
    jobs.append(dict(case=dict(tag=tag,spec=spec,scope=scope,code=code,names=[it['name'] for it in items]),
        expected=v['proofs'],decl_sha=v['exact_decl'],target_sha=q['decl_sha'],source_sha=v['source_sha']))
def reconstruct(q,p,a,r,i,old,oldcard,vis,pub,e,raw,jobs):
    b=parse(raw['content']);fid='L'+str(r)+str(i)
    require(e['reply_sha']==sha(raw['content']) and raw['finish']==e['finish'] and e['markers']==b['markers'],'parse mismatch')
    require(e['public_in']==sorted(pub) and e['visible_in']==sorted(vis),'visibility')
    require(e['lemma_goal']==b['fact'] and bool(e['attempted'])==bool(b['proof']),'submission drift')
    require(e['action']==sha([' '.join(b[k].split()) for k in ('fact','justify','proof')]),'action mismatch')
    require(e['role']==q['assignment']['roles'][i-1] and e['round']==r and e['seat']==i,'seat identity')
    fact=None;shared=False;res=e['lemma']
    require(bool(res)==bool(b['fact'] and b['justify']),'unaccounted fact')
    if res and res['ok']:
        audit_positive(f'{p}.{a}.{r}{i}.lemma',q,res,b['fact'],b['justify'],vis,True,jobs)
        shared=r in [2,3,4] and all(k in pub for k in res['direct'])
        fact=dict(id=fid,seat=i,round=r,goal=b['fact'],items=res['items'],decl_sha=q['decl_sha'],direct=res['direct'],share=shared,source_sha=res['source_sha'])
        vis[fid]=fact
    require(shared==e['shared'],'private fact released')
    main=e['full'];require(main['ok']==e['verified'],'reported full win')
    if main['ok']:audit_positive(f'{p}.{a}.{r}{i}.full',q,main,q['goal'],b['proof'],vis,False,jobs)
    elif not b['proof']:require(main['error']=='no PROOF submitted','no proof error')
    def status(x):return ('verified' if x['ok'] else x['error']) if x else 'none'
    feedback='FACT: '+status(res)+'\nPROOF: '+status(main)
    mine=dict(old['own'])
    if fact:mine[fid]=fact
    memory=dict(note=trim(b['note'],160),last=trim(b['proof'] or b['justify'],380),diag=trim(feedback,225),
             own=mine,errors=old['errors']+[e['error']])
    require(sha(memory)==e['private_sha'],'private replay')
    allow=pub|({fid} if shared else set())
    tip=re.sub(r'\bL[1-6][1-4]\b',lambda m:m[0] if m[0] in allow else '(private)',b['tip'])
    require(tip==e['tip'],'tip source')
    canon=lambda t:re.sub(r'[\s(){}$\\*]','',t.lower()).replace('>=','≥').replace('<=','≤').replace('!=','≠')
    formulas=[f['goal'] for f in mine.values() if not f['share']]
    if not shared and b['fact']:formulas.append(b['fact'])
    if '(private)' in tip or re.search(r'(?im)^\s*(?:NOTE|PROOF|JUSTIFY|FACT|Private note|Last own attempt|Verified facts of your own|Private Lean feedback|New messages from other seats|Old public board)\b',tip):policy='private-or-section'
    elif any(len(canon(x))>=3 and canon(x) in canon(tip) for x in formulas):policy='private-formula'
    else:policy='ok'
    require(e['tip_policy']==policy,'tip withholding mismatch')
    if policy!='ok':tip=''
    facts={fid:fact} if shared else oldcard['facts'] if oldcard else {}
    card={'tip':'','facts':facts,'seat':i}
    card['tip']=trim(tip,max(0,446-nt(render(card))))
    require(r!=1 or not facts,'private R1')
    require(nt(render(card))==e['card_n']<=448 and sha(card)==e['card_sha'],'published card drift')
    return memory,card
class Replay:
    def __init__(self,partial=False):
        self.partial=partial
        plan=read(DATA/'precommit.json')
        require(plan['sha']==sha(plan['body']) and plan['body']['template']==sha(SYSTEM),'precommit')
        for name,h in plan['body']['sources'].items():require(fhash(ROOT/name)==h,'sealed code drift '+name)
        for name,h in plan['body']['inputs'].items():require(fhash(V3/name)==h,'sealed pool drift')
        self.qs=plan['body']['questions']
        inputs=rows(V3/'solver/probe10.jsonl')+rows(V3/'solver/probe6.jsonl')
        meta=rows(V3/'pool/probe.jsonl')
        require(len(inputs)==len(meta)==len(self.qs)==16,'partition size')
        for j,(t,x) in enumerate(zip(inputs,meta),1):
            p=f'P{j:02}';q=self.qs[p]
            require(x['split']=='probe' and x['position']==j and q['id']==p and q['source_id']==x['id'],'bad question')
            require(all(t[k]==q[k]==x[k] for k in ('binders','goal','opens')) and q['type_hash']==x['type_hash'] and sha(decl(q))==q['decl_sha']==x['decl_sha'],'drift')
        for d in ['alg','num','dis','fun']:
            for i in range(4):require(sorted(q['assignment']['roles'][i] for q in self.qs.values() if q['domain']==d)==list(S),'role imbalance')
        self.jobs=[];self.rec=[];self.seen=set();self.evidence={}
        self.out=collections.Counter();self.seats=collections.defaultdict(list)
        db=sqlite3.connect((LOG/'probe.sqlite').as_uri()+'?mode=ro'+('' if partial else '&immutable=1'),uri=True)
        db.row_factory=sqlite3.Row
        for rec in db.execute('select * from seats order by id'):
            self.seats[rec['p'],rec['arm'],rec['r'],rec['i']].append(dict(rec))
        db.close()
    def play(self,p,a,alloc=None,prefix_state=None):
        q=self.qs[p];origin=None;clear=[]
        if a=='prefix':
            priv=[blank() for _ in S];baseline=[];rounds=[1,2]
        else:
            clear=[] if a[-1]=='0' else list(S) if a[-1]=='4' else alloc['half']
            priv=[blank() if k in clear else copy.deepcopy(v) for k,v in enumerate(prefix_state['priv'],1)]
            baseline=copy.deepcopy(prefix_state['board']);origin=sha(prefix_state);rounds=[3,4,5]
        board=[];barriers=[];evs=[]
        for r in rounds:
            path=DATA/'rounds'/p/a/(str(r)+'.json')
            if self.partial and not path.exists():return None
            env=read(path);b=env['body']
            require(sha(b)==env['sha'],'checkpoint hash')
            es=b['events'];nxt=[];cards=[];hashes=[]
            require(len(es)==4,'incomplete round')
            for i in S:
                act=es[i-1]
                old=board if a=='prefix' else baseline
                live=[k for k in board if k['seat']!=i] if a.startswith('on') and r>3 else []
                before=priv[i-1]
                msg,vis,pub=request(q,r,i,before,old,live)
                require(act['req_sha']==sha(msg),'request hash')
                new_count=3 if r==2 else len(live)
                require(new_count==act['peer_cards'],'peer count')
                if a.startswith('off'):
                    require(not live and '\nNew messages from other seats\nempty\nVerified facts of your own (local proofs)\n' in msg['messages'][1]['content'],'new off messages')
                    require(not any(int(k[1])>2 and int(k[2])!=i for k in vis),'postfork leak')
                    self.out['off_checked']+=1
                if a.startswith('on') and r>3:self.out['on_new_cards']+=len(live)
                if a!='prefix' and r==3 and i in clear:
                    require(before==blank(),'improper reset')
                    self.out['resets_checked']+=1
                if a=='prefix' and r==1:require(not vis and not old and before==blank(),'R1 leak')
                key=(p,a,r,i);attempts=self.seats[key]
                for x in attempts:
                    require(x['request']==canonical(msg) and x['reqsha']==sha(msg),'wire mismatch '+str(key))
                    require(x['response_sha']==sha(json.loads(x['answer'])) and json.loads(x['answer'])['request_sha']==x['reqsha'],'response mismatch')
                    self.seen.add(x['id'])
                good=[x for x in attempts if x['status']=='ok']
                require(len(good)==1 and attempts[-1]==good[0] and all(k['status']=='failed' for k in attempts[:-1]),'duplicate success')
                rr=json.loads(good[0]['answer'])
                require(rr['valid'] and rr['http']==200 and rr['model']=='step-5','wrong model')
                memory,card=reconstruct(q,p,a,r,i,before,board[i-1] if board else None,vis,pub,act,rr,self.jobs)
                self.rec.append(dict(p=p,a=a,r=r,i=i,seat_ids=[x['id'] for x in attempts],request_sha=sha(msg),reply_sha=act['reply_sha'],
                    peer_cards=new_count,private_in=sha(before),old_board=sha(old),new_board=sha(live),origin=origin,visible=act['visible_in'],verified=act['verified']))
                nxt.append(memory);cards.append(card);hashes.append(sha(msg))
            require(b['priv']==nxt and b['board']==cards,'seat state drift')
            require(b['meta']==dict(p=p,branch=a,round=r,origin=origin,requests=hashes,private_in=sha(priv),board_in=sha(board),frozen_in=sha(baseline),reset=clear),'fork metadata')
            priv=nxt;board=cards;evs.extend(es)
            barriers.append(dict(round=r,sha=sha(b),board_sha=sha(cards),private_sha=sha(nxt),requests=hashes))
        solved=any(e['full']['ok'] for e in evs)
        if a=='prefix':
            prefix_state=dict(q=q,priv=priv,board=board,events_sha=sha(evs),barrier_sha=sha(barriers),solved=solved,
                template_sha=sha(SYSTEM),options=dict(effort='low',max_tokens=4096,temperature=0.2,seed=True,format=3))
            origin=sha(prefix_state)
            require(read(DATA/'frozen'/(p+'.json'))==dict(sha=origin,body=prefix_state),'recreated freeze')
        doc=dict(p=p,arm=a,origin=origin,barriers=barriers,reset=clear,solved=solved,events=evs,decl_sha=q['decl_sha'])
        require(doc==read(DATA/'blocks'/p/(a+'.json')),'block')
        return prefix_state
    def run(self):
        states={p:self.play(p,'prefix') for p in self.qs}
        if all(states.values()) and (DATA/'selection.json').exists():
            sel=read(DATA/'selection.json')
            free=[p for p in states if not states[p]['solved']]
            require(free==sel['unsolved'],'eligibility')
            if len(free)<=10:selected=free
            else:
                c=collections.Counter();priority=[];rest=[]
                for p in free:
                    d=self.qs[p]['domain'];c[d]+=1
                    (priority if c[d]<=2 else rest).append(p)
                selected=sorted((priority+rest)[:8])
            require(selected==sel['selected'] and set(sel['allocation'])==set(selected),'selection')
            require(sel['origins']=={p:sha(b) for p,b in states.items()},'origin')
            pair=collections.Counter();individual=collections.Counter()
            for idx,p in enumerate(selected):
                alloc=sel['allocation'][p];half=alloc['half'];n=len(selected)
                require(len(set(half))==2 and set(half)<=set(S),'mask')
                pair[tuple(sorted(half))]+=1;individual.update(half)
                seq=['off2','on0','off4','on2','off0','on4']
                require(alloc['order']==seq[idx%6:]+seq[:idx%6],'arm schedule')
                for a in ARMS:self.play(p,a,alloc,states[p])
            require(all(len(selected)//6<=pair[ab]<=math.ceil(len(selected)/6) for ab in itertools.combinations(S,2)),'pair counts')
            self.out['pair_counts']={str(x)+str(y):pair[x,y] for x,y in itertools.combinations(S,2)}
            self.out['seat_counts']=[individual[i] for i in S]
            if not self.partial:
                require(len(self.rec)==128+72*len(selected) and len(self.seen)==sum(map(len,self.seats.values())),'unaccounted wires')
                require(self.out['off_checked']==36*len(selected),'off coverage')
                require(len(list((DATA/'blocks').glob('*/*.json')))==16+6*len(selected),'extra blocks')
        elif not self.partial:raise ValueError('incomplete experiment')
        self.out.update(valid_payloads=len(self.rec),wire_checks=len(self.seen),positive_candidates=len(self.jobs),model_mismatch=0)
        print('replay',dict(self.out))
        if self.partial:return
        for file,xs in [('request_replay.jsonl',self.rec),('clean_jobs.jsonl',self.jobs)]:
            (AUDIT/file).write_text(''.join(canonical(x)+'\n' for x in xs))
        put(AUDIT/'replay.json',dict(self.out))
if __name__=='__main__':Replay('--partial' in sys.argv).run()
