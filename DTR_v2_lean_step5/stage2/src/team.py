"""Barrier-synchronous stateless completions and immutable, hash-bound forks."""
import copy,re,random,textwrap,os,collections,itertools
from common import *
from design import ARMS,branch,reset_set,OPTIONS
from verifier import check_target,declaration
os.environ['TIKTOKEN_CACHE_DIR']=str(ROOT/'data/tokenizer')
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
def hseed(q,r,i,resample=False):
    return int(sha(['DTR-S2-independent-v1' if resample else 'DTR-S2-common-v1',q['decl_sha'],r,i])[:7],16)
def seats(q,arm):
    return reset_set(q,arm)
R3_RULE="""Prioritize a complete proof of the target. If you cannot finish it, build on the verified public progress to establish ONE new, useful private intermediate lemma for a specific next step. The proposition must be absent from the public board, including equivalent restatements. Do not repeat a public fact, a hypothesis or a tautology. NONE is allowed. TIP is public: give only a strategy or warning and never state, paraphrase or imply the new private FACT in TIP. Put private details in NOTE only. Budget your reasoning. Produce Lean code now."""
def fixed_request(q,r,i,me,c0,peers,config,resample=False):
    check_target(q)
    visible=dict(me['own'])
    for c in c0+peers:
        if c:visible.update(c['facts'])
    public={k for c in c0+peers if c for k in c['facts']}
    local='\n'.join(f"{k} : {v['goal']}" for k,v in sorted(me['own'].items()) if k not in public)
    last=me['last']
    role=ROLES[q['assignment']['roles'][i-1]-1]
    fid=f'L{r}{i}'
    sharing=r in (2,4,5)
    constraint='Intended for sharing. Justify independently of private lemmas.' if sharing else 'It stays private.'
    def show(cards):return '\n\n'.join(card_text(x) for x in cards if x) or 'empty'
    query=f"""Target
{declaration(q)}
Seat {i}, round {r} of 6. {role} Adapt if needed.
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
    if r==3:query=query.rsplit("Your new FACT id is",1)[0]+f"Your new FACT id is {fid}. It stays private. "+R3_RULE
    msg=[dict(role='system',content=template(config)),dict(role='user',content=query)]
    req=dict(model='step-5',messages=msg,max_tokens=config['max_tokens'],reasoning_effort=config['effort'])
    if config.get('seed',True):req['seed']=hseed(q,r,i,resample)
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
        if x.startswith('by\n') or x.startswith('by '):x=x[3:]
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
            share=r in (2,4,5) and set(result['direct'])<=public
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
    return event,priv,fact
def frozen_path(q):return ROOT/'data/snapshots'/(q['id']+'.json')
def load_frozen(q):
    p=frozen_path(q);a=read(p)
    require(sha(a['body'])==a['sha'] and a['body']['q']==q and a['sha']==p.with_suffix('.sha256').read_text().strip(),'snapshot integrity')
    return a
def freeze(q,priv,board,events,config):
    body=dict(q=q,priv=priv,c0=board,events_sha=sha(events),solved=any(e['verified'] for e in events),config=config,template=sha(template(config)),engine=fhash(__file__))
    p=frozen_path(q);a={'body':body,'sha':sha(body)}
    put(p,a,locked=True)
    h=p.with_suffix('.sha256')
    if not h.exists():h.write_text(a['sha']+'\n');h.chmod(0o400)
    return load_frozen(q)
def fork(q,arm):
    frozen=load_frozen(q);b=frozen['body']
    require(not b['solved'],'solved prefix')
    require(b['template']==sha(template(b['config'])) and b['engine']==fhash(__file__),'engine drift')
    reset=seats(q,arm)
    priv=[blank() if i in reset else copy.deepcopy(p) for i,p in enumerate(b['priv'],1)]
    return priv,b['c0'],frozen['sha'],b['config']
def event_path(q,arm):return ROOT/'logs/runs'/q['id']/(arm+'.json')
def run(q,arm,w,guard,config=None):
    require(arm=='prefix' or branch(arm) in ARMS,'bad arm')
    prefix=arm=='prefix'
    if prefix:
        priv=[blank() for _ in range(4)];c0=[];origin=None
    else:priv,c0,origin,config=fork(q,arm)
    board=[];events=[];barriers=[]
    for t in (1,2,3):
        r=t if prefix else t+3
        work=[]
        for i in range(1,5):
            # No same-round visibility. No post-split messages in off arms.
            peers=[] if prefix or branch(arm).startswith('off') else [x for x in board if x['seat']!=i]
            work.append(fixed_request(q,r,i,priv[i-1],board if prefix else c0,peers,config,arm.startswith('r')))
        responses=guard.batch(q,arm,t,[x[0] for x in work])
        nxt=[];cards=[]
        for i,(response,(request,visible,public)) in enumerate(zip(responses,work),1):
            require(response['request_sha']==sha(request),'wrong payload')
            e,new,card=solve(w,q,r,i,response,visible,public,priv[i-1])
            prev=board[i-1] if board else None
            c=new_card(i,e['tip'],card if card and card['share'] else None,prev)
            e.update(peer_cards=0 if prefix or branch(arm).startswith('off') or t==1 else 3,card_n=count(card_text(c)),card_sha=sha(c),private_sha=sha(new))
            for res in ('full','lemma'):
                if e.get(res):e[res].pop('seconds',None)
            events.append(e);cards.append(c);nxt.append(new)
        priv=nxt;board=cards
        barriers.append(dict(r=r,board_sha=sha(cards),private_sha=sha(priv),payload_sha=[sha(x[0]) for x in work]))
        print('round recorded',r,utctime(),flush=True)
    if prefix:
        draft=dict(q=q,priv=priv,board=board,events=events,config=config,barriers=barriers)
        put(draft_path(q),draft,locked=True)
        if not (ROOT/'data/tip_review.json').exists():
            print('staged',q['id'],'full',sum(e['verified'] for e in events),'verified facts',sum(bool(e['lemma'] and e['lemma']['ok']) for e in events),flush=True)
            return draft
        return commit(draft)
    else:require(origin==load_frozen(q)['sha'],'snapshot mutation')
    doc=dict(id=q['id'],arm=arm,origin=origin,reset=sorted(seats(q,arm)),barriers=barriers,events=events,
             solved=any(e['verified'] for e in events),config=config,decl_sha=q['decl_sha'])
    put(event_path(q,arm),doc,locked=True)
    return doc

def draft_path(q):
    return ROOT/'logs/prefix_drafts'/(q['id']+'.json')
def commit(draft):
    q=draft['q']
    dec=read(ROOT/'data/tip_review.json')[q['id']]
    require(sha(draft)==dec['sha'],'prefix review binding')
    board=copy.deepcopy(draft['board']);events=copy.deepcopy(draft['events']);bars=copy.deepcopy(draft['barriers'])
    for seat in dec['withhold']:
        require(seat in (1,2,3,4),'invalid seat')
        board[seat-1]['tip']=''
        events[7+seat]['tip']=''
        events[7+seat]['card_n']=count(card_text(board[seat-1]))
        events[7+seat]['card_sha']=sha(board[seat-1])
    bars[2]['board_sha']=sha(board)
    f=freeze(q,draft['priv'],board,events,draft['config'])
    doc=dict(id=q['id'],decl_sha=q['decl_sha'],arm='prefix',origin=f['sha'],reset=[],barriers=bars,events=events,
             solved=f['body']['solved'],config=draft['config'])
    put(event_path(q,'prefix'),doc,locked=True)
    return doc
