from pilot import *
def audit(out):
    ids=read(out/'cohort.json')
    plan=read(out/'plan.json')['pool']
    selected=[]
    for q in plan:
        f=out/q['id']/'prefix/snapshot.json'
        if f.exists():
            s=read(f)
            rounds=[read(f.parent/f'r{r}.json')['items'] for r in (1,2)]
            assert sha(rounds)==s['history'] and notes(rounds)==s['notes']
            assert any(e['verified'] for e,_,_ in sum(rounds,[]))==s['solved']
            if not s['solved']:selected.append(q['id'])
        else:assert not any(t['position']>q['position'] and t['domain']==q['domain'] and t['id'] in ids for t in plan)
    assert selected==ids
    for q in ids:
        base=out/q
        snap=read(base/'prefix/snapshot.json')
        for a in ARMS:
            prev=[]
            for r in (3,4,5):
                obj=read(base/a/f'r{r}.json')
                assert obj['parent']==sha(prev or snap) and len(obj['items'])==4
                for i,(e,p,c) in enumerate(obj['items'],1):
                    path=base/a/f'r{r}s{i}.input'
                    data=read(path)
                    assert data['peers']==([j for j in SEATS if i!=j] if r>=4 and a!=ARMS[-1] else [])
                    assert 'Old public board\nempty\n' in data['prompt']
                    if r==3 and i!=1:assert data==read(base/ARMS[0]/path.name)
                    if a==ARMS[-1] and i!=1:assert all(x[-1]==str(i) and int(x[1])>=3 for x in data['visible'])
                    if r==3:assert data['visible']==sorted(initial(a,snap['notes'],i)['own'])
                    if e['verified']:
                        assert e['full']['ok'] and all(set(v['axioms'])<={'propext','Classical.choice','Quot.sound'} for v in e['full']['proofs'])
                prev=obj['items']
    return ids
