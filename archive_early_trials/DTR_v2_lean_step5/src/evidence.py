"""Log-based audit of proposition diversity, verified dependencies and error agreement."""
from metrics import *
import csv
def norm_prop(s):
    x=re.sub(r'\s+','',s)
    while len(x)>1 and x[0]=='(' and x[-1]==')':
        d=0
        for n,t in enumerate(x):
            d+=(t=='(')-(t==')')
            if not d:break
        if n!=len(x)-1:break
        x=x[1:-1]
    return x
def normalize(s):
    s=re.sub(r'\b(?:h[a-zA-Z_0-9₀-₉]*|L[1-6][1-4]|DtrLemma[1-6][1-4])\b','H',s)
    s=re.sub(r'[✝†]\w*|\?m\.\d+|_uniq\.\d+','_',s)
    s=re.sub(r'<input>:\d+:\d+:|:([0-9]+):([0-9]+):','',s)
    return re.sub(r'\s+','',s)[:150]
def strict_error(e,parts):
    s=e['full'].get('error','')
    if not s or s.startswith('safety:') or not parts['proof']:return ''
    loc=re.search(r'<input>:(\d+):(\d+):',s)
    j=int(loc[1])-3 if loc else 0
    code=parts['proof'].splitlines()
    line=code[j] if 0<=j<len(code) else code[0]
    msg=re.sub(r'^.*?error(?:\([^)]+\))?:\s*','',s,flags=re.S)
    lines=[a.strip() for a in msg.splitlines() if a.strip()]
    detail=next((a for a in lines if '⊢' in a),'')
    if not detail and len(lines)>1:detail=lines[1]
    return '|'.join((normalize(lines[0]) if lines else 'unknown',normalize(detail),normalize(line)))
def error_kind(e):
    if e['verified']:return 'success'
    if not e['attempted']:return 'no_full_body'
    why=e['full'].get('error','')
    if why.startswith('safety:'):return 'gate_or_id'
    if why.startswith('body:') or re.search(r'unexpected (token|end)|invalid syntax|expected end of input',why,re.I):return 'syntax'
    if 'heartbeat' in why or 'timed out' in why:return 'timeout'
    return 'elab_or_tactic'
def dependencies(v):
    if not v.get('ok'):return set()
    graph={a['name']:[n for n in a['deps'] if re.fullmatch('DtrLemma[1-6][1-4]',n)] for a in v['proofs']}
    last=v['proofs'][-1]['name']
    reached=set();todo=[last]
    while todo:
        cur=todo.pop()
        for a in graph[cur]:
            if a not in reached:reached.add(a);todo.append(a)
    return {s.replace('DtrLemma','L') for s in reached}
def write_table(name,records,fields=None):
    path=ROOT/'analysis'/name
    with path.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=fields or list(records[0]));w.writeheader();w.writerows(records)
def extract():
    questions,runs=getruns();qs={q['id']:q for q in questions}
    facts_table=[];error_table=[];edges=[];per_run=[];sigs=[];tips=[]
    for q,d in runs.items():
        p=d['prefix']
        props={};priv=set();pub=set();pfx_err=None
        for arm,run in d.items():
            oldprops=props.copy()
            byid={**props};used=set();full_used=set()
            ref_n=dep_n=0;cross_n=0;mentions=[];fresh=set();same=0;cross_round=0;onboard=0
            prior=set();freq=Counter();eligible_pairs=0;n_strict=0;kinds=Counter();nonparse=0;peer_tips=0
            for block in e_byround(run):
                block_sigs=[];proof_sigs=[]
                for e in block:
                    i=e['seat'];t=e['round'];key=f'L{t}{i}'
                    response=readable(run,e);parts=parse(response['content'])
                    err=strict_error(e,parts)
                    block_sigs.append(err)
                    kind_label=error_kind(e);kinds[kind_label]+=1
                    proof_sigs.append(err if kind_label=='elab_or_tactic' else '')
                    peer_tips+=int(t>1 and any(int(u)!=i for u in re.findall(r'\bfrom seat\s*([1-4])\b',parts['tip'],re.I)))
                    if err:
                        cross_round+=int(err in prior);freq[err]+=1;n_strict+=1
                    if not e['verified']:
                        error_table.append(dict(id=q,arm=arm,r=t,seat=i,kind=kind_label,finish=e['finish'],raw=e['full'].get('error','')[:650],action=parts['proof'][:480],coarse=e['error'] or '',strict=err))
                    if facts(e):
                        g=norm_prop(e['lemma_goal']);byid[key]=g;fresh.add(g)
                        if arm=='prefix':
                            props[key]=g
                            (pub if e['shared'] else priv).add(g)
                        facts_table.append(dict(id=q,arm=arm,r=t,seat=i,alias=key,public=int(e['shared']),goal=e['lemma_goal'],norm=g,proof_sha=e['lemma']['source_sha'],direct=','.join(e['lemma']['direct'])))
                    peers={k for k in e['public_in'] if int(k[-1])!=i}
                    refs=set(re.findall(r'\bL[1-6][1-4]\b',parts['justify']+' '+parts['proof']))&peers
                    ref_n+=len(refs);onboard+=bool(peers)
                    for k in refs:
                        mentions.append(k)
                    used_here=set()
                    for kind in ('full','lemma'):
                        v=e.get(kind) or {}
                        if not v.get('ok'):continue
                        for dep in dependencies(v):
                            require(dep in byid,'unmapped dependency')
                            used_here.add(dep)
                            earlier=int(dep[1])<t
                            if earlier:
                                dep_n+=1;cross_n+=int(dep[-1]!=str(i))
                                if dep in oldprops:
                                    used.add(oldprops[dep])
                                    if kind=='full':full_used.add(oldprops[dep])
                            edges.append(dict(id=q,arm=arm,r=t,seat=i,kind=kind,from_id=dep,from_goal=byid[dep],direct=int(dep in v.get('semantic',v['direct'])),peer=int(dep[-1]!=str(i)),prior=int(earlier),inherited=int(dep in oldprops),public=int(dep in e['public_in'])))
                    if refs or re.search('from seat',parts['tip'],re.I):
                        tips.append(dict(id=q,arm=arm,r=t,seat=i,tip=parts['tip'][:450],references=sorted(refs),used=sorted(used_here&peers),valid_peers=sorted(peers)))
                for a,b in combinations(block_sigs,2):
                    eligible_pairs+=bool(a and b)
                    same+=int(a and a==b or False)
                prior.update(s for s in block_sigs if s)
                nonparse+=sum(int(bool(a and a==b)) for a,b in combinations(proof_sigs,2))
            if arm=='prefix':pfx_err={s for s,n in freq.items() if n>=2}
            overlap=freq.keys()&pfx_err
            per_run.append(dict(id=q,arm=arm,distinct_facts=len(fresh),prefix_distinct=len(set(props.values())),prefix_private=len(priv),prefix_public=len(pub),
                                private_only=len(priv-pub),used=len(used),full_used=len(full_used),used_private=len(used&(priv-pub)),used_public=len(used&pub),
                                peer_visible_attempts=onboard,peer_mentions=ref_n,cross_proof_edges=cross_n,prior_edges=dep_n,
                                strict_failures=n_strict,strict_repeats=sum(v-1 for v in freq.values()),repeated_in_later_round=cross_round,
                                strict_same=same,nonparse_same=nonparse,peer_tips=peer_tips,kinds=dict(kinds),strict_eligible_pairs=eligible_pairs,old_signatures=len(pfx_err),old_recur=len(overlap),old_exposure=sum(freq[s] for s in overlap)))
    write_table('facts.csv',facts_table,['id','arm','r','seat','alias','public','goal','norm','proof_sha','direct'])
    write_table('first_errors.csv',error_table,['id','arm','r','seat','kind','finish','raw','action','coarse','strict'])
    write_table('proof_dependencies.csv',edges,['id','arm','r','seat','kind','from_id','from_goal','direct','peer','prior','inherited','public'])
    put(ROOT/'analysis/citation_claims.json',tips)
    put(ROOT/'analysis/mechanisms.json',per_run)
    return per_run
if __name__=='__main__':
    m=extract()
    for x in m[-5:]:print(x['id'],x['arm'],{k:x[k] for k in ['distinct_facts','private_only','peer_mentions','cross_proof_edges','strict_failures','strict_same']})
