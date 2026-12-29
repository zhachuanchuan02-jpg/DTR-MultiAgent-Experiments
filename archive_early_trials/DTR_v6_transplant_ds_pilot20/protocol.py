"""Stage 1 prompt and marker grammar with explicit stage 2 isolation."""
from common import *
from verifier import check_target, declaration, seal, category
import copy, textwrap, collections
from functools import lru_cache

NAMES={}
STEMS={}
WHOLE=set()
FRAGMENTS=set()
def configure(shield):
    global NAMES,WHOLE,FRAGMENTS,STEMS
    STEMS=shield.get("stems",{})
    NAMES={int(n):set(values) for n,values in shield['names'].items()}
    WHOLE=set(shield['whole_proof_sha'])
    FRAGMENTS=set(shield['fragments'])
    suspicious.cache_clear()

LABELS=re.compile(r'(?i)\b(?:putnam\w*|imo\w*|aime\w*|minif2f\w*|formalmath\w*|olympi?d|omni|hardmath|blue_prove|u-math|(?:19|20)\d\d|V4[PMX]\d+|DTR[_-]\w*|(?:on|off)[0-4]|wave[12])\b|main_pool|provenance_private|(?:^|[\s"(\x60])(?:[a-z]:[\\/]|[~.]{1,2}/|/(?:[\w.-]+/)+)|\b\w+\.lean\b|https?://')
SECTIONS=re.compile(r'(?im)^\s*(?:TIP|NOTE|PROOF|JUSTIFY|FACT|Private note|Last own attempt|Verified facts of your own|Private Lean feedback|New messages from other seats|Old public board|Target|Your new FACT id)\s*(?:$|:)')

@lru_cache(maxsize=8192)
def suspicious(s):
    if LABELS.search(s):return True
    if sha(s) in WHOLE or sha(s.strip()) in WHOLE:return True
    compact=''.join(s.lower().split())
    if STEMS:
        for i in range(len(compact)-5):
            hit=STEMS.get(sha(compact[i:i+6]))
            if hit and any(sha(compact[i:i+n]) in NAMES[n] for n in hit):return True
    else:
        for n,digests in NAMES.items():
            if not digests:continue
            for i in range(len(compact)-n+1):
                if hashlib.sha256(compact[i:i+n].encode()).hexdigest() in digests:return True
    if FRAGMENTS and any(sha(compact[i:i+64]) in FRAGMENTS for i in range(len(compact)-63)):return True
    return False

def blind(s):
    return '' if suspicious(s) else s
UNIT='Unicode characters'
def clip(s,n):return s[:n].strip()
def count(s):return len(s)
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
def fixed_request(q,r,i,me,c0,peers,config):
    check_target(q)
    visible=dict(me['own'])
    for c in c0+peers:
        if c:visible.update(c['facts'])
    public={k for c in c0+peers if c for k in c['facts']}
    local='\n'.join(f"{k} : {v['goal']}" for k,v in sorted(me['own'].items()) if k not in public)
    last=me['last']
    role=ROLES[q['assignment']['roles'][i-1]-1]
    fid=f'L{r}{i}'
    sharing=r in (1,2,3,4)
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
    return msg,visible,public
def parse(content):
    """Last marker wins separately per field, even if the final field is empty.
    Never search earlier alternatives for a passing proof. Gate 1.5 compatibility."""

    s=re.sub(r'(?im)^[ \t]*`{3}(?:lean4?|text)?[ \t]*$','',content).strip()
    parts=re.split(r'(?im)^[ \t]*(?:\*\*)?(TIP|NOTE|FACT|JUSTIFY|PROOF)(?:\*\*)?[ \t]*(?:[:：](?:\*\*)?[ \t]*|(?:\r?\n|$))',s)
    d={k.lower():textwrap.dedent(v).strip() for k,v in zip(parts[1::2],parts[2::2])}
    for k in ['tip','note','fact','justify','proof']:d.setdefault(k,'')
    d['compliant']=parts[1::2]==['TIP','NOTE','FACT','JUSTIFY','PROOF'] and all(d.values())
    for k in ['justify','proof']:
        x=d[k]
        x=re.sub(r'\A[ \t]*(?::=\s*)?by(?=\s|$)[ \t]*(?:\r?\n)?','',x,count=1)
        x=textwrap.dedent(x).strip('\n')
        d[k]='' if x.upper() in ('NONE','N/A','-') else x
    if d['fact'].upper() in ('NONE','N/A','-'):d['fact']=''
    d['markers']=[k.upper() for k in parts[1::2]]
    return d
TOK=re.compile(r'(?<![\w.])(exact|apply|simp_all|simp|simpa|aesop|omega|ring_nf|ring|linarith|nlinarith|norm_num|field_simp|rw|rwa|have|calc|rcases|cases|by_cases|constructor|induction|positivity|gcongr|decide|grind|interval_cases|ext|push_cast|norm_cast|convert|refine|use|contradiction|by_contra|obtain|unfold|tauto|polyrith|linear_combination|exact_mod_cast|funext|congr|subst|rfl|intro|change|specialize|left|right)\b')
def tactics(body):
    # Lean supports nested block comments.
    clean=[]
    depth=0
    j=0
    while j<len(body):
        if body.startswith('/-',j):
            depth+=1
            clean.append(' ')
            j+=2
        elif depth and body.startswith('-/',j):
            depth-=1
            j+=2
        elif not depth and body.startswith('--',j):
            j=body.find('\n',j)
            if j<0:break
        else:
            if not depth:clean.append(body[j])
            j+=1
    return TOK.findall(''.join(clean))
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
        if suspicious(parts['fact']):result=dict(ok=False,error='withheld label')
        elif re.sub(r'\s+','',parts['fact'])==re.sub(r'\s+','',q['goal']):
            result=dict(ok=False,error='identical to target')
        else:
            result=w.verify(q,parts['justify'],visible,side=(fid,parts['fact']))
        if result['ok']:
            share=r in (1,2,3,4) and (r>=3 or set(result['direct'])<=public)
            fact=dict(id=fid,seat=i,round=r,goal=parts['fact'],items=result['items'],decl_sha=q['decl_sha'],
                       direct=result['direct'],share=share,source_sha=result['source_sha'],exact_decl=result['exact_decl'],semantic=result['semantic'])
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
    tip=e['tip']
    if '(private)' in tip or re.search(r'(?im)^\s*(?:NOTE|PROOF|JUSTIFY|FACT|Private note|Last own attempt|Verified facts of your own|Private Lean feedback|New messages from other seats|Old public board)\b',tip):return '','private-or-section'
    norm=lambda s:re.sub(r'\s+|[(){}$\\*]','',s).lower().replace('>=','≥').replace('<=','≤').replace('!=','≠')
    exclude=[f['goal'] for f in priv['own'].values() if not f['share'] and e['round']<3]
    if e['lemma_goal'] and not e['shared']:exclude.append(e['lemma_goal'])
    if any(len(norm(x))>=3 and norm(x) in norm(tip) for x in exclude):return '','private-formula'
    if SECTIONS.search(tip) or re.search(r'(?i)(?:<input>:\d|unsolved goals|private (?:note|feedback)|\berror:|\b(?:sorry|admit|native_decide)\b|^(\s*)?(?:exact|rw|simp|have|apply|by)\b)',tip,re.M):return '','feedback-or-proof'
    if any(len(norm(x))>=8 and norm(x) in norm(tip) for x in (priv['last'],priv['diag'],priv['note'])):return '','private-text'
    return tip,'ok'
def solve_and_card(worker,q,r,i,response,visible,public,old,prev):
    e,new,fact=solve(worker,q,r,i,response,visible,public,old)
    tip,policy=public_tip(e,new)
    risky=suspicious(response['content'])
    if risky:
        policy='quarantine'
        tip=''
        new['own']=dict(old['own'])
        e['shared']=False
        fact=None
    for k in ('last','note','diag'):
        new[k]='' if risky else blind(new[k])
    e.update(quarantined=risky,kept_previous=bool(prev and prev['facts'] and not e['shared']),
        full_class=category(e['full']),lemma_class=category(e['lemma']))
    c=new_card(i,tip,fact if fact and fact['share'] else None,prev)
    e.update(tip_policy=policy,card_n=count(card_text(c)),card_sha=sha(c),private_sha=sha(new))
    return e,new,c

SMALL=seal(dict(binders='(n : ℕ)',goal='n = n',args=['n'],opens=''))
SMOKE=BAN+'Synthetic Lean 4.33.1 smoke check. Reply exactly with these five fields, one marker per line, for '+declaration(SMALL)+'\nTIP\nUse reflexivity.\nNOTE\nDirect.\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\nrfl'

def smoke_ok(worker,text):
    d=parse(text)
    require(d['compliant'] and not d['fact'] and not d['justify'] and not suspicious(text),'smoke protocol')
    result=worker.verify(SMALL,d['proof'])
    require(result['ok'],'smoke Lean rejected')
    result.pop('seconds',None)
    return result

def snap(q,rounds):
    require(len(rounds)==2 and [x['round'] for x in rounds]==[1,2],'incomplete prefix')
    last=rounds[1]
    return sealed(dict(question=q['id'],target=q['decl_sha'],type_hash=q['type_hash'],
        roles=q['assignment']['roles'],private=last['private'],board=last['board'],
        history=[sha(x) for x in rounds],event_hashes=[[sha(e) for e in x['events']] for x in rounds],
        solved=any(e['full']['ok'] for x in rounds for e in x['events'])))

def start(q,block,arm,slot,snapshot):
    if block=='prefix':
        require(arm=='prefix' and not slot and not snapshot,'invalid prefix')
        return [blank() for _ in SEATS],[],[],None,[]
    require(block in ('primary','repeat') and arm in ARMS and block in slot['queues'],'invalid arm')
    frozen=check_sha(snapshot,'entry')
    require(frozen['question']==q['id'] and frozen['target']==q['decl_sha'] and
        frozen['roles']==q['assignment']['roles'] and not frozen['solved'],'prefix not eligible')
    clear=slot['masks'][int(arm[-1])]
    return [blank() if i in clear else copy.deepcopy(v) for i,v in enumerate(frozen['private'],1)],copy.deepcopy(frozen['board']),[],snapshot['sha'],clear

def visible_origin(q,b,ref,fact):
    return [q,'prefix' if int(ref[1])<=2 else b,ref,fact['exact_decl']]

def request(q,block,a,r,i,priv,c0,board,origin,clear,parent,slot):
    peers=[c for c in board if c['seat']!=i] if a.startswith('on') and r>=4 else []
    old=board if block=='prefix' else c0
    require(len(peers)==(3 if a.startswith('on') and r>=4 else 0) and len(old)==(0 if r==1 else 4),'visibility timeline')
    msg,visible,public=fixed_request(q,r,i,priv[i-1],old,peers,OPTIONS)
    text=BAN+msg[0]['content']+'\n\n'+msg[1]['content']
    require(not suspicious(q['opens']+'\n'+declaration(q)) and all(not suspicious(card_text(c)) for c in old+peers)
        and all(not suspicious(priv[i-1][k]) for k in ('note','last','diag')) and
        all(not suspicious(f['goal']) for f in visible.values()) and not LABELS.search(text),'input leak')
    meta=dict(kind='seat',question=q['id'],block=block,arm=a,round=r,seat=i,slot=slot['slot'] if slot else None,
        role=q['assignment']['roles'][i-1],target=q['decl_sha'],type_hash=q['type_hash'],
        snapshot=origin,parent=parent,clear=clear,visible={k:visible_origin(q['id'],block,k,v) for k,v in visible.items()},
        public=sorted(public),old_cards=[sha(c) for c in old],private=sha(priv[i-1]),
        new_cards=[sha(c) for c in peers],new_peers=[c['seat'] for c in peers],unit=UNIT,input_local=len(text))
    return text,meta,visible,public

def process(worker,q,req,b,old,previous):
    text,m,visible,public=req
    parsed=parse(b['text'])
    response=dict(content=b['text'],request_sha=b['request_sha'],finish=b['finish_reasons'])
    e,new,c=solve_and_card(worker,q,m['round'],m['seat'],response,visible,public,old,previous)
    e.update(m,attempt=b['key'],usage=b['usage'],output_local=len(b['text']),tool_count=b['tool_count'],
        parsed_sha=sha(parsed),five_tag=parsed['compliant'],truncated=b['truncated'],
        truncated_source=b['truncated_source'],elapsed_ns=b['elapsed_ns'])
    return [e,new,c]

def join(q,b,a,r,parent,origin,items,at,prepared,checks):
    require(len(items)==4 and [x[0]['seat'] for x in items]==list(SEATS),'round barrier')
    return dict(question=q,block=b,arm=a,round=r,parent=parent,origin=origin,events=[x[0] for x in items],
        private=[x[1] for x in items],board=[x[2] for x in items],barrier=at,prepared=prepared,checks=checks)
