"""Proof-carrying inventory, frozen before any suffix results."""
from common import *
from team import load_frozen,mask2
from pilot import selected,eligible
from evidence import norm_prop,write_table
import csv,subprocess,sys
E=ROOT/'lean_env'
A=ROOT/'analysis'
D=ROOT/'data'
def show(only):
    qs=read(D/'calibration.json')
    for q in qs:
        j=q['id'];p=ROOT/'logs/prefix_drafts'/(j+'.json')
        if not p.exists() or only and j not in only:continue
        d=read(p);es=d['events']
        print(j,'wins',sum(e['verified'] for e in es),'length',sum(e['finish']=='length' for e in es))
        for e in es:
            if (e['lemma'] or {}).get('ok'):
                print('pub' if e['shared'] else 'pri',f"L{e['round']}{e['seat']}",e['lemma_goal'])
def runlean():
    pre='import Mathlib\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 450000\nset_option maxRecDepth 2000\nopen scoped Real Nat Topology Polynomial BigOperators'
    body=[pre];checks=[]
    for p in sorted((ROOT/'qa').glob('sem_*.fragment')):
        item=p.stem[4:]
        src=p.read_text()
        require(not re.search(r'\b(?:sorry|sorryAx|admit|axiom|native_decide|trustCompiler|implemented_by|unsafe|run_tac|def|set_option|import|opaque)\b',src),'forbidden proof')
        ns='Compare'+item
        names=re.findall(r'(?m)^theorem (\w+)',src)
        require(len(names)==len(set(names))>0,'no theorem')
        body.extend(['namespace '+ns,src]+['#print axioms '+k for k in names]+['end '+ns])
        checks.extend(ns+'.'+k for k in names)
    file=E/'Gate15Semantics.lean'
    file.write_text('\n'.join(body)+'\n')
    t=utctime()
    status=subprocess.run([str(E/'runlean'),file.name],cwd=E,env={'HOME':str(Path.home()),'PATH':'/usr/bin:/bin'},stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1400)
    output=status.stdout.decode()
    (ROOT/'logs/Gate15Semantics.log').write_text(output)
    ax={n:sorted(set(a.split(', '))-{''}) for n,a in re.findall(r"'(Compare[\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",output)}
    ok=status.returncode==0 and sorted(checks)==sorted(ax) and all(set(x)<={'propext','Classical.choice','Quot.sound'} for x in ax.values()) and 'sorry' not in output
    result=dict(ok=ok,started=t,finished=utctime(),tests=len(checks),axioms=ax,source_sha=fhash(file),log_sha=sha(output))
    put(A/'semantic_lean.json',result)
    print('Lean equivalence / separation certificates',ok,len(ax))
    if not ok:
        print('\n'.join(t[:135] for t in output.splitlines() if 'error' in t)[:900])
        raise SystemExit(1)
def aggregate(lock):
    qs,plan=selected()
    inspected=eligible();cases=[];inventory=[];pairwise=[]
    decisions=list(csv.DictReader((D/'semantics.tsv').open(),delimiter='\t'))
    sr=read(A/'semantic_lean.json');require(sr['ok'] and sr['source_sha']==fhash(E/'Gate15Semantics.lean') and sr['log_sha']==fhash(ROOT/'logs/Gate15Semantics.log'),'semantic certificate')
    require(all(d['id'] in plan['order'] for d in decisions),'not in probe')
    if lock:
        require(not any(p.parent.name!='prefix' for p in (ROOT/'logs/calls').glob('*/*/*.json')),'suffix already started')
    for q in qs:
        i=q['id'];f=load_frozen(q);b=f['body']
        original=read(ROOT/'logs/runs'/i/'prefix.json')
        p={f"L{e['round']}{e['seat']}":e for e in original['events'] if (e['lemma'] or {}).get('ok')}
        pub={k for c in b['c0'] for k in c['facts']}
        priv=set(p)-pub
        require(pub=={k for k,e in p.items() if e['shared']},'visible groups')
        require({k for seat in b['priv'] for k in seat['own']}==set(p),'verified fact set')
        require(all(k in b['priv'][int(k[-1])-1]['own'] for k in priv),'holder')
        ds=[d for d in decisions if d['id']==i]
        claims=[k for d in ds for k in d['aliases'].split(',')]
        require(len(claims)==len(set(claims)) and set(claims)==set(p),'uncovered '+i)
        codes={k:d['group'] for d in ds for k in d['aliases'].split(',')}
        require(len(set(codes.values()))==len(ds),'duplicate group')
        for k,e in p.items():
            inventory.append(dict(id=i,alias=k,owner=e['seat'],stage=e['round'],public=int(k in pub),group=codes[k],goal=e['lemma_goal'],proof_sha=e['lemma']['source_sha'],decl_sha=q['decl_sha']))
            for x,y in p.items():
                if k<x:
                    same=norm_prop(e['lemma_goal'])==norm_prop(y['lemma_goal'])
                    if same:require(codes[k]==codes[x],'exact aliases split apart')
                    pairwise.append(dict(id=i,a=k,b=x,exact=int(same),grouped=int(codes[k]==codes[x]),a_class=codes[k],b_class=codes[x]))
        groups=[]
        for d in ds:
            tags=set(d['aliases'].split(','));status=d['status']
            require(status in ('public','earlier','tip','unique','trivial','uncertain','target'),'unrecognized status')
            require(bool(tags & pub)==(status=='public'),'verification map')
            cite=[] if d['certificates']=='-' else d['certificates'].split(',')
            require(all('Compare'+i+'.'+t in sr['axioms'] for t in cite),'missing certificate')
            require(len(d['reason'])>3,'rationale')
            groups.append(dict(**d,private=sorted(tags&priv),public=sorted(tags&pub),owners=sorted({int(k[-1]) for k in tags&priv}),
                    unique=int(status=='unique'),frozen_only=int(status in ('earlier','unique'))))
        cases.append(dict(id=i,solved=b['solved'],selected=i in inspected,grouped=groups,private=len(priv),public=len(pub),
                 unique=sum(d['unique'] for d in groups),frozen_only=sum(d['frozen_only'] for d in groups),
                 hash=f['sha'],board_sha=sha(b['c0']),history_sha=fhash(ROOT/'logs/prefix_drafts'/(i+'.json'))))
    stats=dict(snapshots=cases,inspection=inspected,decision_sha=fhash(D/'semantics.tsv'),certificate_sha=sr['source_sha'],
               groups=sum(d['unique'] for d in cases if d['selected']),with_unique=sum(d['unique']>0 for d in cases if d['selected']),
               freeze_groups=sum(d['frozen_only'] for d in cases if d['selected']),with_frozen=sum(d['frozen_only']>0 for d in cases if d['selected']))
    if lock:
        put(D/'semantic_lock.json',dict(utc=utctime(),sha=sha(stats),content=stats),locked=True)
    else:require(sha(stats)==read(D/'semantic_lock.json')['sha'],'semantic lock changed')
    write_table('prefix_facts.csv',inventory,['id','alias','owner','stage','public','group','goal','proof_sha','decl_sha'])
    write_table('prefix_pairs.csv',pairwise,['id','a','b','exact','grouped','a_class','b_class'])
    put(A/'semantic_groups.json',stats)
    print(len(inventory),'accepted prefix facts /',len(pairwise),'pairs',stats['groups'],'strict,',stats['freeze_groups'],'frozen')
if __name__=='__main__':
    if sys.argv[1]=='show':show(sys.argv[2:])
    elif sys.argv[1]=='compile':runlean()
    elif sys.argv[1] in ('lock','check'):aggregate(sys.argv[1]=='lock')
    else:raise SystemExit(2)
