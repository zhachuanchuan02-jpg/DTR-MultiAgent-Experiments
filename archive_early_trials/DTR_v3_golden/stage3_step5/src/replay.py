"""Offline reconstruction. Never imports the online protocol, dispatcher or verifier."""
import re, json, tiktoken, textwrap, copy, collections
from pathlib import Path
from common import read, canonical, sha, require, S, ARMS, ROOT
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
        v=z[k]
        if k=='proof':
            if v.startswith(':='):
                stripped=v[2:].lstrip(' \n\t\r')
                if re.match(r'^by([ \t\n]|\r\n|$)',stripped):v=stripped
            v=re.sub(r'^by(\r\n|[ \n\t]|$)','',v,count=1)
        else:v=re.sub(r'^by[ \n]','',v,count=1)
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
    seed=int(sha(['DTR-V3-stage3-common-v1',q['decl_sha'],r,i])[:7],16)
    return dict(model='step-5',temperature=0.2,reasoning_effort='low',max_tokens=4096,seed=seed,
                messages=[dict(role='system',content=SYSTEM),dict(role='user',content=txt)]),{**local,**published},set(published)
REF=re.compile(r'(?<![\w.])L([1-6][1-4])(?!\w)')
def rebuild(q,body,lemmas,name,goal):
    clean='\n'.join(row.partition('--')[0].rstrip() for row in body.expandtabs(2).splitlines()) if '\t' not in body else '\n'.join(row.partition('--')[0].rstrip() for row in body.replace('\t','  ').splitlines())
    clean=textwrap.dedent(clean).strip('\n')
    require(clean and not re.search(r'\b(?:sorry\w*|admit\w*|axiom)\b',body,re.I) and not re.search(r'\b(?:unsafe|native_decide|nativeCompute|run_tac|elab|Dtr\w*)\b',clean,re.I),'unsafe raw proof')
    prior={}
    def plug(m):
        k=m[0]
        require(k in lemmas and lemmas[k]['decl_sha']==q['decl_sha'],'unavailable proof')
        for a in lemmas[k]['items']:
            if a['name'] in prior:require(prior[a['name']]==a,'conflicting lemma')
            prior[a['name']]=a
        return '(@DtrLemma'+m[1]+''.join(' '+t for t in q.get('args',[]))+')'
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
        require(proof['name']==z['name'] and proof['forallKernel'] is True and set(proof['axioms'])<=AX,'untrusted declaration')
        line=decl(q,z['name'],z['goal'])+'\n'+z['body']+'\n'
        code+=line
        verified+=line+'#print axioms '+z['name']+'\n'
    require(len(items)==len(v['proofs']) and sha(verified)==v['source_sha'],'source mismatch '+tag)
    if not is_side:
        last=v['proofs'][-1]
        if 'base_type_hash' in last:
            require(last['base_type_hash']==q['type_hash'],'full base type drift')
        if len(items)==1 or 'base_type_hash' not in last:
            require(last['type_hash']==q['type_hash'],'full target type drift')
    semantic=['L'+x[len('DtrLemma'):] for x in v['proofs'][-1]['deps']]
    use=sorted(set(semantic)|{m[0] for m in REF.finditer(body)}) if is_side else semantic
    require(v['semantic']==semantic and v['direct']==use,'dependency release drift')
    jobs.append(dict(tag=tag,decl_sha=v['exact_decl'],target_sha=q['decl_sha'],source_sha=v['source_sha']))
def reconstruct(q,p,a,r,i,old,oldcard,vis,pub,e,raw,jobs,attempted):
    b=parse(raw['content']);fid='L'+str(r)+str(i)
    require(e['reply_sha']==sha(raw['content']) and raw['finish']==e['finish'] and e['markers']==b['markers'],'parse mismatch')
    require(e['public_in']==sorted(pub) and e['visible_in']==sorted(vis),'visibility')
    require(e['lemma_goal']==b['fact'] and bool(e['attempted'])==bool(b['proof']),'submission drift')
    require(e['action']==sha([' '.join(b[k].split()) for k in ('fact','justify','proof')]),'action mismatch')
    require(e['role']==q['assignment']['roles'][i-1] and e['round']==r and e['seat']==i,'seat identity')
    fact=None;shared=False;res=e['lemma']
    require(bool(res)==bool(b['fact'] and b['justify']),'unaccounted fact')
    def record(kind,body,side,expected,skip):
        attempted.append(dict(tag=f'{p}.{a}.{r}{i}.{kind}',p=p,arm=a,r=r,i=i,kind=kind,
                              q=q,body=body,visible=dict(vis),side=side,expected=expected,skip=skip))
    if res:
        same=''.join(b['fact'].split())==''.join(q['goal'].split())
        if same:require(res==dict(ok=False,error='identical to target'),'identical side goal')
        record('lemma',b['justify'],(fid,b['fact']),res,'identical to target' if same else None)
    if res and res['ok']:
        audit_positive(f'{p}.{a}.{r}{i}.lemma',q,res,b['fact'],b['justify'],vis,True,jobs)
        shared=r in [2,3,4] and all(k in pub for k in res['direct'])
        fact=dict(id=fid,seat=i,round=r,goal=b['fact'],items=res['items'],decl_sha=q['decl_sha'],direct=res['direct'],share=shared,source_sha=res['source_sha'])
        vis[fid]=fact
    require(shared==e['shared'],'private fact released')
    main=e['full'];require(main['ok']==e['verified'],'reported full win')
    record('full',b['proof'],None,main,None if b['proof'] else 'no PROOF submitted')
    require(e['has_action']==any(b[k] for k in ('fact','justify','proof')),'action flag')
    require(e['tactics']==routes(b['proof']),'strategy mismatch')
    require(e['error']==error_key(main.get('error'),b['proof']),'error tag mismatch')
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


# Deliberately separate from protocol.tactics: these tags are policy inputs.
_ROUTES=set(('exact apply simp_all simp simpa aesop omega ring_nf ring linarith '
    'nlinarith norm_num field_simp rw rwa have calc rcases cases by_cases constructor '
    'induction positivity gcongr decide grind interval_cases ext push_cast norm_cast '
    'convert refine use contradiction by_contra obtain unfold tauto polyrith '
    'linear_combination exact_mod_cast funext congr subst rfl intro change specialize left right').split())
def routes(body):
    clean='\n'.join(line.partition('--')[0] for line in body.split('\n'))
    return [v for v in re.findall(r'(?<![.\w])(\w+)\b',clean) if v in _ROUTES]

def error_key(error,body):
    if not body or not error or any(t in error for t in ('forbidden','empty or oversize')):return None
    pos=re.search(r'<input>:(\d+):\d+:',error)
    line_number=0 if pos is None else int(pos.group(1))-3
    lines=body.splitlines()
    row=lines[line_number] if 0<=line_number<len(lines) else lines[0]
    tactic=next(iter(routes(row) or routes(body)),'other')
    first=re.sub(r'^.*?error(?:\([^)]*\))?:\s*','',error,flags=re.DOTALL).partition('\n')[0]
    signature=re.sub(r'<input>:[0-9:]+|\b(?:h\w*|[a-z])\b|[✝†]\w*','_',first)[:110]
    literals=re.findall(r'\b(?:[A-Z]\w*\.\w+|\d+)\b',row)[:4]
    return signature+'|'+tactic+'|'+','.join(literals)

class Replay:
    """Regenerate all calls including retries from immutable receipts, using only
    frozen input declarations, the prescribed mask and previously verified seats.
    Call finish() once all expected branches have been played.
    """
    def __init__(self,folder,attempts):
        self.data=Path(folder)/'data'
        require(ROOT in self.data.resolve().parents,'unexpected audit path')
        self.jobs=[];self.certified=[];self.rec=[];self.seen=set()
        self.seats=collections.defaultdict(list)
        self.ids=set();self.expected=set();self.origins={}
        self.out=collections.Counter()
        for row in attempts:
            x=dict(row)
            require(x['id'] not in self.ids,'duplicate attempt id')
            self.ids.add(x['id'])
            self.seats[x['p'],x['arm'],x['r'],x['i']].append(x)
        for group in self.seats.values():group.sort(key=lambda x:x['id'])
    def receipt(self,key,msg):
        group=self.seats.get(key,[])
        require(group and group[-1]['status']=='ok' and all(v['status']=='failed' for v in group[:-1]),'not one final valid seat')
        req=canonical(msg);digest=sha(msg)
        require([v['attempt'] for v in group]==list(range(1,len(group)+1)),'retry order')
        for x in group:
            require(x['id'] not in self.seen and x['request']==req and x['reqsha']==digest,'attempt body mismatch')
            ans=json.loads(x['answer'])
            require(canonical(ans)==x['answer'] and x['response_sha']==sha(ans) and ans['request_sha']==digest,'response binding')
            require(ans['local_input']==sum(nt(t['content']) for t in msg['messages']) and ans['local_output']==nt(ans.get('content','')),'local token count')
            require(bool(ans['valid'])==(x['status']=='ok'),'receipt status')
            self.seen.add(x['id'])
        require(ans['http']==200 and ans['model']=='step-5','wire model or HTTP drift')
        return ans,[x['id'] for x in group]
    def get(self,path):
        require(path.resolve()==path.absolute() and path not in self.expected,'duplicate or linked artifact')
        self.expected.add(path)
        return read(path)
    def play(self,q,arm,reset,prefix_state):
        p=q['id'];prefix=arm=='prefix'
        require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_-]{0,31}',p) and (prefix or arm in ARMS),'invalid identifiers')
        require(sorted(set(reset))==reset and all(type(i) is int and i in S for i in reset),'invalid mask')
        if prefix:
            require(prefix_state is None and not reset,'invalid prefix')
            origin=None;priv=[blank() for _ in S];baseline=[];rounds=(1,2)
        else:
            require(prefix_state and prefix_state['q']==q and not prefix_state['solved'] and
                    sha(prefix_state)==self.origins.get(p),'unknown, changed or solved prefix')
            priv=[copy.deepcopy(before) if i not in reset else blank() for i,before in enumerate(prefix_state['priv'],1)]
            baseline=copy.deepcopy(prefix_state['board']);origin=self.origins[p];rounds=(3,4,5)
        events=[];barriers=[];board=[]
        for r in rounds:
            saved=self.get(self.data/'rounds'/p/arm/f'{r}.json')
            b=saved['body'];es=b['events']
            require(saved==dict(sha=sha(b),body=b) and len(es)==4,'barrier integrity')
            nxt=[];cards=[];hashes=[]
            for i in S:
                peer=[board[j-1] for j in S if j!=i] if r in (4,5) else []
                old=board if prefix else baseline
                before=priv[i-1];act=es[i-1]
                msg,vis,pub=request(q,r,i,before,old,peer)
                require(act['req_sha']==sha(msg),'request hash')
                num=3 if r in (2,4,5) else 0
                require(num==act['peer_cards'],'peer count')
                if peer:
                    require({k['seat'] for k in peer}==set(S)-{i},'peer set')
                    self.out['on_new_cards']+=len(peer)
                if r==1:require(not vis and not old and before==blank(),'R1 leak')
                if r==3 and i in reset:
                    require(before==blank() and set(vis)==pub,'private facts survived reset')
                    self.out['resets_checked']+=1
                for name,v in vis.items():
                    require(v['decl_sha']==q['decl_sha'] and v['id']==name and v['round']<r and
                            (v['seat']==i or (v['share'] and name in pub)),'illegal lemma scope')
                raw,ids=self.receipt((p,arm,r,i),msg)
                mem,card=reconstruct(q,p,arm,r,i,before,board[i-1] if board else None,
                                     vis,pub,act,raw,self.certified,self.jobs)
                self.rec.append(dict(p=p,a=arm,r=r,i=i,seat_ids=ids,request_sha=sha(msg),
                                     reply_sha=act['reply_sha'],peer_cards=num,private_in=sha(before),
                                     old_board=sha(old),new_board=sha(peer),origin=origin,
                                     visible=act['visible_in'],verified=act['verified']))
                nxt.append(mem);cards.append(card);hashes.append(sha(msg))
            require(b['priv']==nxt and b['board']==cards,'seat state drift')
            require(b['meta']==dict(p=p,branch=arm,round=r,origin=origin,requests=hashes,private_in=sha(priv),
                                    board_in=sha(board),frozen_in=sha(baseline),reset=reset),'fork metadata')
            board=cards;priv=nxt;events.extend(es)
            barriers.append(dict(round=r,sha=sha(b),board_sha=sha(board),private_sha=sha(priv),requests=hashes))
        solved=any(e['full']['ok'] for e in events)
        freeze=None
        if prefix:
            freeze=dict(q=q,priv=priv,board=board,events_sha=sha(events),barrier_sha=sha(barriers),
                        solved=solved,template_sha=sha(SYSTEM),
                        options=dict(effort='low',max_tokens=4096,temperature=0.2,seed=True,format=3))
            origin=sha(freeze)
            require(self.get(self.data/'frozen'/(p+'.json'))==dict(sha=origin,body=freeze),'recreated freeze')
            self.origins[p]=origin
        doc=dict(p=p,arm=arm,origin=origin,barriers=barriers,reset=reset,solved=solved,
                 events=events,decl_sha=q['decl_sha'])
        require(doc==self.get(self.data/'blocks'/p/(arm+'.json')),'recreated block')
        return freeze,doc
    def finish(self):
        require(self.ids==self.seen and len(self.rec)==len(self.seats),'unreplayed attempts')
        files={f for d in ('blocks','rounds','frozen') for f in (self.data/d).rglob('*.json')}
        require(files==self.expected,'unaccounted or missing artifacts')
        return dict(seats=len(self.rec),attempts=len(self.seen),prefixes=len(self.origins),files=len(files),
                    accepted=len(self.certified),jobs=len(self.jobs),**self.out)
