"""Stage 3 five-round, four-seat protocol. No model or filesystem access at import
other than the checksum-pinned local tokenizer configured in common.py.
"""
import re, textwrap, copy
from common import OPTIONS, ARMS, SEATS, sha, require, read, put
import tiktoken
ENC=tiktoken.get_encoding('cl100k_base')
def clip(s,n):
    return ENC.decode(ENC.encode_ordinary(s)[:n]).strip()
def count(s):return len(ENC.encode_ordinary(s))
SYSTEM="""You are one of four independent Lean 4.33.1 solvers. Mathlib is imported; open scoped Real Nat Topology Polynomial BigOperators. Supply concise executable Lean tactics for the fixed target. Public tips are fallible. Only a listed lemma ID (e.g. L12) may be used as a LOCAL proof, without arguments, as in linarith [L12]. No sorry, admit, native_decide, commands, code fences, metavariables, invented names, search tools or long commentary. Never restate the theorem. Use these exact standalone markers, in order:
TIP
Public mathematical strategy, specific subgoal or warning for peers (1-4 sentences, no private IDs).
NOTE
Short private progress record, e.g. what failed and what to try next.
FACT
One useful new intermediate proposition in the target context on one line, or NONE. Do not repeat the goal, a hypothesis or a tautology.
JUSTIFY
Tactics only proving FACT, or NONE. This is checked separately, even if the main attempt fails.
PROOF
Tactics only for the full original goal after := by (no leading by). May use the new lemma ID only if justified. Prioritize ending with complete executable code. Avoid redundant long proofs. No prose after the code."""
def base_template(config):
    if config.get('format',1)==1:return SYSTEM
    return SYSTEM.replace("One useful new intermediate proposition in the target context on one line, or NONE.", "Only the RAW Lean proposition on ONE line, e.g. x ^ 2 + y ^ 2 ≥ 2*x*y (no name, have, :=, markup or explanation). Give a useful new fact in the target context or NONE.").replace("Tactics only proving FACT, or NONE.","Tactics only proving FACT after := by, or NONE. E.g. nlinarith [sq_nonneg (x-y)].").replace("Public mathematical strategy, specific subgoal or warning for peers (1-4 sentences, no private IDs).", "Public mathematical strategy, specific subgoal or warning for peers (1-4 sentences, no private IDs). If you use a peer's idea, start with From seat N.")
def template(config):
    require(config==OPTIONS,'option drift')
    return base_template(config).replace('Give a useful new fact','Quantify any variable local to the target inside FACT. Give a useful new fact').replace('May use the new lemma ID only if justified.', 'Make PROOF independent of your unverified new FACT. Use only listed earlier verified IDs, never this round’s ID.').replace('Use these exact standalone markers, in order:', 'Use these exact standalone markers ONCE each, in order. Provide only one final PROOF:')
ROLES=['Try structural simplification and exact library lemmas.','Try algebraic reduction, inequalities or normalization.','Try constructive witnesses, cases or induction.','Try an alternative to the board, checking boundary cases.']
def blank():
    return dict(note='',last='',diag='',own={},errors=[])
def card_text(c):
    if not c:return ''
    return 'Seat '+str(c['seat'])+'\n'+('\n'.join(f"{k} : {v['goal']} [verified]" for k,v in c['facts'].items())+'\n' if c['facts'] else '')+'Tip (unchecked): '+c['tip']
def new_card(i,tip,fact,prev):
    f={}
    if fact is not None:f={fact['id']:fact}
    elif prev:f=prev['facts']
    card=dict(seat=i,tip='',facts=f)
    n=count(card_text(card))
    require(n<448,'fact too wide')
    card['tip']=clip(tip,max(0,446-n))
    require(count(card_text(card))<=448,'board overrun')
    return card
def hseed(q,r,i):
    return int(sha(['DTR-V3-stage3-common-v1',q['decl_sha'],r,i])[:7],16)
def fixed_request(q,r,i,me,c0,peers,config=OPTIONS):
    from verifier import declaration,check_target
    check_target(q)
    visible=dict(me['own'])
    for c in c0+peers:
        if c:visible.update(c['facts'])
    public={k for c in c0+peers if c for k in c['facts']}
    local='\n'.join(f"{k} : {v['goal']}" for k,v in sorted(me['own'].items()) if k not in public)
    last=me['last']
    role=ROLES[q['assignment']['roles'][i-1]-1]
    fid=f'L{r}{i}'
    sharing=r in (2,3,4)
    constraint='Intended for sharing. Justify independently of private lemmas.' if sharing else 'It stays private.'
    def show(cards):return '\n\n'.join(card_text(x) for x in cards if x) or 'empty'
    context=q['opens']+'\n' if q['opens'] else ''
    query=f"""Target
{context}{declaration(q)}
Seat {i}, round {r} of 5. {role} Adapt if needed.
Old public board
{show(c0)}
New messages from other seats
{show(peers)}
Verified facts of your own (local proofs)
{local or 'empty'}
Private note
{me['note'] or 'empty'}
Last own attempt
{last or 'empty'}
Private Lean feedback
{me['diag'] or 'empty'}
Your new FACT id is {fid}. {constraint} Give a useful partial result if possible even when the full goal is hard. Budget your reasoning. Produce lean code now."""

    query+=" TIP is public. Give only a strategy or warning. Keep private facts, their IDs, proof scripts and private feedback out of TIP. Do not paraphrase a private FACT in TIP."
    msg=[dict(role='system',content=template(config)),dict(role='user',content=query)]
    req=dict(model='step-5',messages=msg,max_tokens=config['max_tokens'],reasoning_effort=config['effort'])
    if config.get('seed',True):req['seed']=hseed(q,r,i)
    if 'temperature' in config:req['temperature']=config['temperature']
    return req,visible,public
def parse(content):
    """Last marker wins separately per field, even if the final field is empty.
    Never search earlier alternatives for a passing proof. Gate 1.5 compatibility."""

    s=re.sub(r'(?im)^[ \t]*`{3}(?:lean4?|text)?[ \t]*$','',content).strip()
    parts=re.split(r'(?im)^[ \t]*(?:\*\*)?(TIP|NOTE|FACT|JUSTIFY|PROOF)(?:\*\*)?[ \t]*(?:[:：](?:\*\*)?[ \t]*|(?:\r?\n|$))',s)
    d={k.lower():textwrap.dedent(v).strip() for k,v in zip(parts[1::2],parts[2::2])}
    for k in ['tip','note','fact','justify','proof']:d.setdefault(k,'')
    for k in ['justify','proof']:
        x=d[k]
        if k=='proof':
            # Exactly one leading wrapper only. Reject nested content at the verifier.
            x=re.sub(r'\A(?::=[ \t\r\n]*)?by(?:[ \t]|\r?\n|$)','',x,count=1)
        elif x.startswith('by\n') or x.startswith('by '):x=x[3:]
        x=textwrap.dedent(x).strip('\n')
        d[k]='' if x.upper() in ('NONE','N/A','-') else x
    if d['fact'].upper() in ('NONE','N/A','-'):d['fact']=''
    d['markers']=[k.upper() for k in parts[1::2]]
    return d
TOK=re.compile(r'(?<![\w.])(exact|apply|simp_all|simp|simpa|aesop|omega|ring_nf|ring|linarith|nlinarith|norm_num|field_simp|rw|rwa|have|calc|rcases|cases|by_cases|constructor|induction|positivity|gcongr|decide|grind|interval_cases|ext|push_cast|norm_cast|convert|refine|use|contradiction|by_contra|obtain|unfold|tauto|polyrith|linear_combination|exact_mod_cast|funext|congr|subst|rfl|intro|change|specialize|left|right)\b')
def tactics(body):return TOK.findall(re.sub(r'--[^\n]*','',body))
def errsig(err,body):
    if not body or not err:return None
    if 'forbidden' in err or 'empty or oversize' in err:return None
    m=re.search(r'<input>:(\d+):(\d+):',err)
    ln=int(m[1])-3 if m else 0
    lines=body.splitlines()
    line=lines[ln] if 0<=ln<len(lines) else lines[0]
    tac=(tactics(line) or tactics(body) or ['other'])[0]
    msg=re.sub(r'^.*?error(?:\([^)]*\))?:\s*','',err,flags=re.S)
    msg=re.sub(r'(<input>:[0-9:]+|\b(?:h\w*|[a-z])\b|[✝†]\w*)','_',msg.split('\n')[0]).strip()[:110]
    constants=re.findall(r'\b(?:[A-Z]\w*\.\w+|\d+)\b',line)[:4]
    return '|'.join([msg,tac,','.join(constants)])
def solve(w,q,r,i,response,visible,public,old):
    parts=parse(response['content'])
    fid=f'L{r}{i}'
    fact=None;result=None;main=parts['proof']
    if parts['fact'] and parts['justify']:
        if re.sub(r'\s+','',parts['fact'])==re.sub(r'\s+','',q['goal']):
            result=dict(ok=False,error='identical to target')
        else:
            result=w.verify(q,parts['justify'],visible,side=(fid,parts['fact']))
        if result['ok']:
            share=r in (2,3,4) and set(result['direct'])<=public
            fact=dict(id=fid,seat=i,round=r,goal=parts['fact'],items=result['items'],decl_sha=q['decl_sha'],
                       direct=result['direct'],share=share,source_sha=result['source_sha'])
            visible={**visible,fid:fact}
    full=w.verify(q,main,visible) if main else dict(ok=False,error='no PROOF submitted')
    diag='FACT: '+('verified' if fact else result['error'] if result else 'none')+'\nPROOF: '+('verified' if full['ok'] else full['error'])
    error=errsig(full.get('error'),main)
    own={**old['own']}
    if fact:own[fid]=fact
    priv=dict(note=clip(parts['note'],160),last=clip(main or parts['justify'],380),diag=clip(diag,225),own=own,errors=old['errors']+[error])
    tip=re.sub(r'\bL[1-6][1-4]\b',lambda m:m[0] if m[0] in public or (m[0]==fid and fact and fact['share']) else '(private)',parts['tip'])
    act=[re.sub(r'\s+',' ',parts[k].strip()) for k in ('fact','justify','proof')]
    event=dict(seat=i,role=q['assignment']['roles'][i-1],markers=parts['markers'],round=r,req_sha=response['request_sha'],action=sha(act),reply_sha=sha(response['content']),public_in=sorted(public),
               visible_in=sorted(k for k in visible if k!=fid),has_action=any(act),tactics=tactics(main),tip=tip,
               error=error,lemma=result,lemma_goal=parts['fact'],shared=bool(fact and fact['share']),full=full,
               verified=full['ok'],finish=response['finish'],attempted=bool(main))
    for kind in ('full','lemma'):
        result=event[kind]
        if result:result.pop('seconds',None)
        if result and result.get('ok'):
            item=result['items'][-1]
            result['exact_decl']=sha("theorem "+item['name']+" "+item['binders']+" : "+item['goal']+" := by")
    return event,priv,fact
def public_tip(e,priv):
    # Withdraw the whole card text on explicit private-ID or formula leakage.
    tip=e['tip']
    if '(private)' in tip or re.search(r'(?im)^\s*(?:NOTE|PROOF|JUSTIFY|FACT|Private note|Last own attempt|Verified facts of your own|Private Lean feedback|New messages from other seats|Old public board)\b',tip):return '','private-or-section'
    norm=lambda s:re.sub(r'\s+|[(){}$\\*]','',s).lower().replace('>=','≥').replace('<=','≤').replace('!=','≠')
    exclude=[f['goal'] for f in priv['own'].values() if not f['share']]
    if e['lemma_goal'] and not e['shared']:exclude.append(e['lemma_goal'])
    if any(len(norm(x))>=3 and norm(x) in norm(tip) for x in exclude):return '','private-formula'
    return tip,'ok'
def solve_and_card(worker,q,r,i,response,visible,public,old,prev):
    e,new,fact=solve(worker,q,r,i,response,visible,public,old)
    tip,policy=public_tip(e,new)
    c=new_card(i,tip,fact if fact and fact['share'] else None,prev)
    e.update(tip_policy=policy,card_n=count(card_text(c)),card_sha=sha(c),private_sha=sha(new))
    return e,new,c


def play(q,arm,reset,prefix_state,pool,dispatch,folder):
    """Advance just one branch. Only a complete, validated round is a barrier.

    The dispatcher owns recovery of individual seats in an interrupted batch.
    No state from a sibling branch is accepted as input.
    """
    from pathlib import Path
    from common import utctime, ROOT
    p=q['id']
    prefix=arm=='prefix'
    require(prefix or arm in ARMS,'unknown arm')
    require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_-]{0,31}',p),'unsafe problem key')
    require(reset==sorted(set(reset)) and all(type(i) is int and i in SEATS for i in reset),'reset seats')
    data=Path(folder)/'data'
    frozen=data/'frozen'/(p+'.json')
    dest=data/'blocks'/p/(arm+'.json')
    rounds=data/'rounds'/p/arm
    for path in (frozen,dest,rounds):
        require(ROOT in path.resolve().parents and path.resolve()==path.absolute(),'invalid run path')
    if prefix:
        require(prefix_state is None and reset==[],'unexpected prefix state')
        origin=None
        priv=[blank() for i in SEATS]
        baseline=[]
    else:
        require(prefix_state and prefix_state['q']==q and prefix_state['solved'] is False,'ineligible')
        origin=sha(prefix_state)
        require(read(frozen)==dict(body=prefix_state,sha=origin),'wrong prefix origin')
        require(prefix_state['options']==OPTIONS and prefix_state['template_sha']==sha(template(OPTIONS)),'prefix options')
        priv=[blank() if i in reset else copy.deepcopy(prefix_state['priv'][i-1]) for i in SEATS]
        baseline=copy.deepcopy(prefix_state['board'])
    board=[];events=[];barriers=[]
    steps=[1,2] if prefix else [3,4,5]
    for r in steps:
        seats=[]
        for i in SEATS:
            live=[] if prefix else [c for c in board if c['seat']!=i]
            seats.append(fixed_request(q,r,i,priv[i-1],board if prefix else baseline,live))
        requests=[x[0] for x in seats]
        meta=dict(p=p,branch=arm,round=r,origin=origin,requests=list(map(sha,requests)),
                  private_in=sha(priv),board_in=sha(board),frozen_in=sha(baseline),reset=reset)
        checkpoint=rounds/(str(r)+'.json')
        require(not checkpoint.is_symlink(),'symlinked round')
        if checkpoint.exists():
            saved=read(checkpoint);body=saved['body']
            require(saved['sha']==sha(body) and body['meta']==meta,'resume drift')
        else:
            # A completed dependent round cannot exist if its parent is absent.
            require(not any((rounds/(str(later)+'.json')).exists() for later in steps if later>r)
                    and not dest.exists() and not (prefix and frozen.exists()),'missing round in committed state')
            start=utctime()
            responses=dispatch(p,arm,r,requests)
            require(len(responses)==4 and [t['request_sha'] for t in responses]==meta['requests']
                    and all(t['valid'] for t in responses),'batch response mismatch')
            received=utctime()
            work=[pool.submit([p,arm,r,i],q,r,i,responses[i-1],visible,public,priv[i-1],
                              board[i-1] if board else None)
                  for i,(_,visible,public) in enumerate(seats,1)]
            es=[];mem=[];cards=[]
            for pending in work:
                e,new,c=pending.result()
                e.update(peer_cards=3 if r in (2,4,5) else 0)
                es.append(e);mem.append(new);cards.append(c)
            body=dict(meta=meta,events=es,priv=mem,board=cards,
                      times=dict(begin=start,received=received,verified=utctime()))
            put(checkpoint,dict(body=body,sha=sha(body)),locked=True)
        board=body['board'];priv=body['priv']
        require(len(board)==len(priv)==len(body['events'])==4,'incomplete barrier')
        for i,e in enumerate(body['events'],1):
            require((e['round'],e['seat'],e['req_sha'])==(r,i,meta['requests'][i-1])
                    and e['private_sha']==sha(priv[i-1]) and e['card_sha']==sha(board[i-1])
                    and board[i-1]['seat']==i and e['verified']==e['full']['ok'],'receipt/round mismatch')
        events.extend(body['events'])
        barriers.append(dict(round=r,sha=sha(body),board_sha=sha(board),private_sha=sha(priv),requests=meta['requests']))
    solved=any(e['verified'] for e in events)
    freeze=None
    if prefix:
        freeze=dict(q=q,priv=priv,board=board,events_sha=sha(events),barrier_sha=sha(barriers),solved=solved,
                    template_sha=sha(template(OPTIONS)),options=OPTIONS.copy())
        origin=sha(freeze)
        put(frozen,dict(sha=origin,body=freeze),locked=True)
    else:
        require(read(frozen)==dict(sha=origin,body=prefix_state) and sha(prefix_state)==origin,'snapshot mutation')
    doc=dict(p=p,arm=arm,origin=origin,barriers=barriers,reset=reset,solved=solved,
             events=events,decl_sha=q['decl_sha'])
    put(dest,doc,locked=True)
    return freeze,doc
