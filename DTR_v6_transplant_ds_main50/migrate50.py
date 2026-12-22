from check import *
def test_keep(base,q,s):
    r2=history(base,s)
    for i in SEATS:
        got=state(KEEP,3,i,[],s,r2)
        expected=(r2[0][1],[row[2] for row in r2[1:]],r2[0][2]) if i==1 else (blank(),[],None)
        require(got==expected,'keep1')
        data=request_data(q,KEEP,3,i,[],s,r2)[0]
        if i!=1:require(data==read(base/ARMS[0]/f'r3s{i}.input'),'leak')
        for r in (4,5):
            require(state(KEEP,r,i,r2,s,r2)==state(ARMS[0],r,i,r2,s,[]),'communication')
def migrate():
    src,dst=output(20),output(50)
    ids=audit(src)
    pool=plan(dst)
    require(len(ids)==20 and pool==read(src/'plan.json')['pool'] and len(pool)==256,'plan')
    files={}
    tasks=[]
    for q in pool:
        base=src/q['id']
        if not (base/'prefix/snapshot.json').exists():continue
        s=read(base/'prefix/snapshot.json')
        if not s['solved']:test_keep(base,q,s)
        for a in ['prefix']+([] if s['solved'] else ARMS):
            tasks.append((q,a,None if a=='prefix' else s))
            for r in ((1,2) if a=='prefix' else (3,4,5)):
                for name in [f'r{r}.json']+[f'r{r}s{i}.{ext}' for i in SEATS for ext in ('input','reply')]:
                    files[base/a/name]=None
        files[base/'prefix/snapshot.json']=None
    require(set(src.glob('*/*/*.reply'))=={p for p in files if p.suffix=='.reply'},'extra replies')
    for p in files:
        target=dst/p.relative_to(src)
        require(p.resolve()==p and target.resolve()==target,'unsafe link')
        files[p]=fhash(p)
        if target.exists():require(fhash(target)==files[p],'destination conflict')
    for p,digest in files.items():
        target=dst/p.relative_to(src)
        if not target.exists():write(target,p.read_text())
        require(fhash(target)==digest==fhash(p),'copy mismatch')
    for q,a,s in tasks:inspect_arm(q,dst/q['id'],a,s)
    print('validated',len(tasks)-5*len(ids),'prefix',len(ids),'cohort',collections.Counter(p.suffix for p in files))
if __name__=='__main__':
    with exclusive():migrate()
