import subprocess as sp,re
from pathlib import Path
repos={'click':'pallets/click','marshmallow':'marshmallow-code/marshmallow','jinja':'pallets/jinja','attrs':'python-attrs/attrs'}
def git(repo,*args):
    return sp.check_output(['git','--git-dir=hidden/history/'+repo,*args])
def candidates(repo):
    s=git(repo,'log','--format=%x00%H %P%n%s%n%b%x01','--name-only','--diff-merges=first-parent','--','*.py').decode(errors='replace')
    for block in s.split('\0')[1:]:
        meta,files=block.split('\x01',1)
        ids,msg=meta.split('\n',1)
        paths=files.strip().splitlines()
        src=[p for p in paths if p.startswith(('src/',repo+'/','jinja2/','attr/')) and p.endswith('.py') and not re.search(r'(^|/)test(s?/|_)',p)]
        tests=[p for p in paths if p.startswith('tests/') and p.endswith('.py')]
        pr=re.search(r'(?:pull request #|\(#|PR #)(\d+)',msg)
        if len(src)>=2 and tests and pr and len(ids.split())>=2:
            yield pr[1],ids.split()[0],ids.split()[1],src,tests,msg.strip().splitlines()[:3]
if __name__=='__main__':
    import sys
    for repo in sys.argv[1:]:
        items=list(candidates(repo));print(repo,len(items))
        for n,_,_,s,t,m in items:print(n,len(s),len(t),m[-1][:85])
