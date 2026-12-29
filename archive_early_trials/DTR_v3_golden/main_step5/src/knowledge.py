"""Pre-fork evidence by proposition group, and its subsequent proof-term footprint."""
from common import *
import subprocess
TACTICS=('assumption','trivial','simp','omega','linarith','ring','norm_num','nlinarith','positivity','rfl')
def alias(e):return 'L'+str(e['round'])+str(e['seat'])
def ancestors(v):
    dag={r['name']:r['deps'] for r in v['proofs']}
    todo=list(dag[v['items'][-1]['name']]);hits=set()
    while todo:
        item=todo.pop()
        if item not in hits:hits.add(item);todo.extend(dag[item])
    return {'L'+s[8:] for s in hits}
def inventory(p):
    b=block(p,'prefix');pre=[e for e in b['events'] if (e['lemma'] or {}).get('ok')]
    frozen=read(DATA/'frozen'/(p+'.json'))['body']
    public={k for c in frozen['board'] for k in c['facts']}
    require(all(int(k[1])==2 for k in public),'private R1 published')
    return {alias(e):dict(goal=e['lemma_goal'],seat=e['seat'],share=bool(e['shared']),board=alias(e) in public,th=e['lemma']['proofs'][-1]['type_hash']) for e in pre}
def semantic():
    root=AUDIT/'knowledge';root.mkdir(exist_ok=True)
    qs=read(DATA/'plan.json')['body']['questions'];s=selection()
    inventory_map={};cases=[];metadata={}
    for p in s['selected']:
        raw=inventory(p)
        priv=[k for k in raw if not raw[k]['share']]
        if not priv:continue
        inventory_map[p]=raw;by_goal={};types={}
        for l,v in raw.items():by_goal.setdefault(v['goal'],[]).append(l);types[v['goal']]=v['th']
        for a in s['allocation'][p]['main']+(s['allocation'][p]['repeat'] if p in s['repeated'] else []):
            for e in block(p,a)['events']:
                fact=e['lemma']
                if fact and fact['ok'] and ancestors(fact).intersection(priv):
                    text=e['lemma_goal'];by_goal.setdefault(text,[]);types[text]=fact['proofs'][-1]['type_hash']
        metadata[p]=list(by_goal.items())
        q=qs[p];scope='open scoped Real Nat Topology Polynomial BigOperators\n'+q['opens']+'\n'
        cases.append(dict(tag=p,binders=q['binders'],scope=scope,goals=list(by_goal)))
    put(root/'inventory.json',inventory_map)
    inp=root/'propositions.jsonl'
    inp.write_text(''.join(canonical(x)+'\n' for x in cases))
    env=dict(HOME=str(ROOT/'lean_env/home'),TMPDIR=str(ROOT/'lean_env/tmp'),PATH='/usr/bin:/bin',LANG='en_US.UTF-8')
    with inp.open('rb') as i,(root/'families.jsonl').open('wb') as f,(root/'errors.log').open('wb') as z:
        cmd=subprocess.run([ROOT/'lean_env/runlean','--run','Knowledge.lean'],stdin=i,stdout=f,stderr=z,env=env,timeout=3000)
    require(cmd.returncode==0,'kernel grouping')
    result=rows(root/'families.jsonl');require(len(result)==len(cases),'lost grouping')
    groups=[];lookup={}
    for z in result:
        p=z['tag'];orig=inventory_map[p]
        require(z['ok'] and len(z['groups'])==len(metadata[p]),'grouping failure '+p)
        lookup[p]={};family=defaultdict(list)
        for (g,ls),i,h in zip(metadata[p],z['groups'],z['hashes']):
            for label in ls:require(orig[label]['th']==h,'statement drift during grouping')
            lookup[p][g]=i;family[i]+=ls
        for i,ls in family.items():
            old=[k for k in ls if not orig[k]['share']]
            if not old:continue
            groups.append(dict(p=p,group=i,aliases=old,all_aliases=ls,holders=sorted({orig[k]['seat'] for k in old}),
                outside=not any(orig[k]['board'] for k in ls),never_public=not any(orig[k]['share'] for k in ls)))
    put(root/'lookup.json',lookup);put(root/'groups_unfiltered.json',groups)
    signal('proposition groups',len(groups),'tasks',len(cases))
def test_one_step():
    from verifier import Worker
    root=AUDIT/'knowledge';qs=read(DATA/'plan.json')['body']['questions']
    inv=read(root/'inventory.json');g=read(root/'groups_unfiltered.json')
    with Worker() as worker:
        for j,z in enumerate(g):
            p=z['p'];tested=[]
            if z['never_public']:
                for name in z['aliases']:
                    goal=inv[p][name]['goal']
                    for t in TACTICS:
                        r=worker.verify(qs[p],t,{},(name,goal))
                        require(not r.get('error','').startswith('safety:'),'unsafe test')
                        unclear=bool(re.search(r'heartbeat|timed out|recursion|resource limit',r.get('error',''),re.I))
                        tested.append(dict(name=name,tactic=t,ok=r['ok'],uncertain=unclear,check=r.get('source_sha') or sha(r.get('error',''))))
                        if r['ok']:break
                    if any(x['ok'] for x in tested):break
            z['strict']=z['never_public'] and bool(tested) and not any(x['ok'] or x['uncertain'] for x in tested)
            z['tests']=tested
            if (j+1)%50==0:signal('knowledge controls',j+1,len(g))
    put(root/'groups.json',g);signal('strict groups',sum(x['strict'] for x in g))
def path_a():
    root=AUDIT/'knowledge';raw=read(root/'groups.json');index=read(root/'lookup.json');s=selection()
    out=[];peer=[]
    for p,a in all_experiments():
        if a=='prefix':continue
        b=block(p,a)
        known={x['group'] for x in raw if x['p']==p}
        first=min((e['round'] for e in b['events'] if e['verified']),default=0)
        for e in b['events']:
            for k in ('full','lemma'):
                v=e[k]
                if not v or not v['ok']:continue
                for l in v['semantic']:
                    if int(l[-1])==e['seat']:continue
                    fresh=int(l[1])>=3
                    require(l in e['visible_in'] and (core(a).startswith('on') or not fresh),'unexpected peer edge')
                    peer.append(dict(p=p,arm=a,round=e['round'],seat=e['seat'],claim=k,source=l,fresh=int(fresh)))
        for z in raw:
            if z['p']!=p or not z['outside']:continue
            live=set(z['holders'])-set(b['reset']);names=set(z['aliases'])
            use=direct=full=firstwin=hits=0
            for e in b['events']:
                for k in ('lemma','full'):
                    v=e[k]
                    if not v or not v['ok']:continue
                    parents=names&ancestors(v)
                    if not parents:continue
                    require(e['seat'] in live and all(int(x[-1])==e['seat'] for x in parents),'private fact leak')
                    hits+=1
                    advance=k=='full' or index[p][v['items'][-1]['goal']]!=z['group']
                    if not advance:continue
                    use=1;direct|=int(bool(set(v['semantic'])&names));full|=int(k=='full');firstwin|=int(k=='full' and first==e['round'])
            out.append(dict(p=p,arm=a,group=z['group'],strict=int(z['strict']),never_public=int(z['never_public']),accessible=int(bool(live)),used=use,direct=direct,full=full,first=firstwin,hits=hits))
    table(ANA/'knowledge_opportunities.csv',out,['p','arm','group','strict','never_public','accessible','used','direct','full','first','hits'])
    table(ANA/'cross_seat_dependencies.csv',peer,['p','arm','round','seat','claim','source','fresh'])
    stat={}
    for arm in ARMS+['rep_'+a for a in ARMS]:
        data=[x for x in out if x['arm']==arm]
        for level in ('outside','never_public','strict'):
            sub=[x for x in data if level=='outside' or x[level]]
            stat[arm+'/'+level]=dict(groups=len(sub),**{k:sum(x[k] for x in sub) for k in ['accessible','used','direct','full','first','hits']})
        other=[x for x in peer if x['arm']==arm]
        stat[arm+'/edges']=dict(peer=len(other),frozen=sum(not x['fresh'] for x in other),new=sum(x['fresh'] for x in other),new_full=sum(x['fresh'] and x['claim']=='full' for x in other))
    put(AUDIT/'knowledgeA.json',stat)
    table(ANA/'knowledge.csv',[dict(arm=k.split('/')[0],level=k.split('/')[1],**v) for k,v in stat.items() if not k.endswith('edges')])
    signal('A knowledge',len(out),len(peer))
if __name__=='__main__':
    if '--score' not in sys.argv:semantic();test_one_step()
    path_a()
