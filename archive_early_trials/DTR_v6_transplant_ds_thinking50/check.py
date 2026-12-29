from pilot import *

def inspect_arm(q,base,a,snap=None):
    prev=[]
    rounds=[]
    r2=history(base,snap) if a in RETAIN else []
    for r in ((1,2) if a=='prefix' else (3,4,5)):
        obj=read(base/a/f'r{r}.json')
        require(obj['parent']==sha(prev or snap) and len(obj['items'])==4,'broken parent')
        for i,(e,p,c) in enumerate(obj['items'],1):
            require(e['seat']==c['seat']==i and e['round']==r,'seat drift')
            validate(base/a,q,a,r,i,prev,snap,r2)
            path=base/a/f'r{r}s{i}.input'
            data=read(path)
            require('Old public board\nempty\n' in data['prompt'],'old board')
            if r==3 and i!=1:require(data==read(base/ARMS[0]/path.name),'newcomer leak')
            if a==OFF and i!=1:require(all(x[-1]==str(i) and int(x[1])>=3 for x in data['visible']),'off leak')
            if e['verified']:
                require(e['full']['ok'] and all(set(v['axioms'])<={'propext','Classical.choice','Quot.sound'} for v in e['full']['proofs']),'proof')
        prev=obj['items']
        rounds.append(prev)
    if a=='prefix':
        s=read(base/a/'snapshot.json')
        require(s==dict(history=sha(rounds),notes=notes(rounds),solved=any(e['verified'] for e,_,_ in sum(rounds,[]))),'snapshot drift')
        return s

def audit(out):
    ids=read(out/'cohort.json')
    meta=metadata()
    require(read(out/'plan.json')==meta,'plan drift')
    screened=list(out.glob('*/prefix/snapshot.json'))
    pool=meta['pool'][:len(screened)]
    require(len(ids)==50 and len(pool)==len(screened),'size')
    selected=[]
    for q in pool:
        base=out/q['id']
        s=inspect_arm(q,base,'prefix')
        if not s['solved']:
            selected.append(q['id'])
            for a in ALL:inspect_arm(q,base,a,s)
    require(selected==ids and pool[-1]['id']==ids[-1],'screening drift')
    require(read(out/'overlap.json')==[k for k in ids if k in meta['priority']],'overlap')
    return ids
