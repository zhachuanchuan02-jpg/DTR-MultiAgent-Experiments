from common import *
from candidates import git,candidates,repos
import io,re,sys
def screen(repo,item):
    n,h,b,s,tests,m=item
    key=repo+'-'+n
    with zipfile.ZipFile(io.BytesIO(git(repo,'archive','--format=zip',b))) as z:
        paths=[p for p in z.namelist() if p.startswith(('src/','tests/',repo+'/','jinja2/')) and not p.endswith('/')]
        visible=[p for p in paths if p not in tests and re.match('tests/test_.*[.]py$',p) and not re.search('async|debug|typing|mypy|ext|utils|api|benchmark|import|arguments',p)][:3]
        if key=='marshmallow-1230':visible=['tests/test_decorators.py']
        if not visible:visible=[p for p in paths if '/test_' in p and p.endswith('.py')][:1]
        if not visible:return
        guard(sum(z.getinfo(p).file_size+8192 for p in paths)*2)
        with zipfile.ZipFile('bases/'+key+'.zip','w',8) as out:
            for p in paths:out.writestr(p,z.read(p))
    d=Path('hidden')/key;d.mkdir(exist_ok=True)
    for kind,files in [('test',tests),('gold',s)]:
        (d/(kind+'.patch')).write_bytes(git(repo,'diff',b,h,'--',*files))
    t=dict(id=key,repo=repos[repo],pr=int(n),base_commit=b,commit=h,files=s,visible=visible,regression=[p for p in tests if '/test_' in p],title=m[-1] if m[0].startswith('Merge pull') else m[0])
    names=re.findall(r'^\+ *(?:async )?def (test_\w+)',(d/'test.patch').read_text(),re.M)
    if key=='click-3902':names=names[:1]
    if key=='jinja-1095':names=['test_spontaneous_env']
    if not names or not t['regression']:return
    save(d/'nodes.json',['-k',' or '.join(names)])
    r=check(t);t['old_passed']=passed(r['old']);save(d/'results.json',r)
    print(key,[(k,v['rc'],v['out'].strip().splitlines()[-1][:90]) for k,v in r.items()],flush=True)
    if [x['rc'] for x in r.values()]==[0,1,0,0] and 'FAILED tests/' in r['base']['out']:
        freeze_nodes(t,r)
        t['runs']={k:dict(rc=v['rc'],s=v['s']) for k,v in r.items()}
        return t
if __name__=='__main__':
    guard()
    Path('bases').mkdir(exist_ok=True)
    pool=load('pool24.json') if Path('pool24.json').exists() else []
    if not pool and not sys.argv[1:]:
        sys.argv.extend(load('hidden/selection.json'))
    if not sys.argv[1:]:
        for t in pool:
            guard(8_000_000)
            d=Path('hidden')/t['id']
            r=check(t)
            if ([x['rc'] for x in r.values()]!=[0,1,0,0] or 'FAILED tests/' not in r['base']['out']
                or ' passed' not in r['gold']['out'] or len(set(t['files']))<2):
                raise RuntimeError((t['id'],r))
            freeze_nodes(t,r)
            t['old_passed']=passed(r['old'])
            save(d/'results.json',r)
            t['runs']={k:dict(rc=v['rc'],s=v['s']) for k,v in r.items()}
            print(t['id'],t['runs'],flush=True)
        save('pool24.json',pool)
    for a in sys.argv[1:]:
        repo,*nums=a.split(',')
        for item in candidates(repo):
            guard()
            if item[0] in nums and len(pool)<24 and not any(t['id']==repo+'-'+item[0] for t in pool):
                t=screen(repo,item)
                if t:pool.append(t);save('pool24.json',pool)
    print(len(pool),guard())
