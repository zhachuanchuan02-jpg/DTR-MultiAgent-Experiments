import os, time, json, tempfile, subprocess as sp, zipfile, signal
from pathlib import Path
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
PY=ROOT/'.venv/bin/python'
LIMIT=450_000_000
def guard(reserve=0):
    total=0
    def walk(path):
        nonlocal total
        with os.scandir(path) as it:
            for e in it:
                try:
                    s=e.stat(follow_symlinks=False)
                    total+=max(s.st_size,s.st_blocks*512)
                    if total+reserve>=LIMIT: raise RuntimeError('450 MB disk limit')
                    if e.is_dir(follow_symlinks=False):walk(e.path)
                except FileNotFoundError:pass
    walk(ROOT)
    return total
def load(p):return json.loads(Path(p).read_text())
def save(p,data):
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
    b=json.dumps(data,ensure_ascii=False,indent=2).encode()
    guard(len(b)+8192)
    tmp=p.with_suffix('.tmp');tmp.write_bytes(b);tmp.replace(p)
def unpack(task,w):
    with zipfile.ZipFile('bases/'+task['id']+'.zip') as z:
        guard(sum(i.file_size+8192 for i in z.infolist()))
        z.extractall(w)
def apply(w,diff):
    if diff:
        sp.run(['git','apply','--whitespace=nowarn','-'],input=diff.encode(),cwd=w,check=True,stderr=sp.PIPE)
def passed(r):
    import re
    matches=re.findall(r'\b(\d+) passed\b',r['out'])
    return int(matches[-1]) if matches and r['rc']==0 else 0

def pytest(w,tests,timeout=5,secure=False,exclude=()):
    scratch=w/'.scratch'
    scratch.mkdir(exist_ok=True)
    xml=scratch/'report.xml'
    xml.unlink(missing_ok=True)
    cmd=[str(PY),'-B','-c',(ROOT/'node_probe.py').read_text(),json.dumps(list(exclude)), '--junitxml='+str(xml),'-c','/dev/null','--rootdir', str(Path(w).resolve()), '--confcutdir', str(Path(w).resolve()), '-p','no:cacheprovider','--disable-warnings','--tb=short','-q','-r','f',*tests]
    if secure:
        from isolation import isolate
        cmd=isolate(w,cmd)
    env=dict(PATH='/usr/bin:/bin',HOME=str(w),TMPDIR=str(w/'.scratch' if secure else w),PYTHONHASHSEED='1',LANG='en_US.UTF-8',PYTHONPATH=str(w/'src'),PYTEST_DISABLE_PLUGIN_AUTOLOAD='1')
    start=time.monotonic()
    p=sp.Popen(cmd,cwd=w,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,start_new_session=True)
    try:
        while True:
            remaining=timeout-(time.monotonic()-start)
            if remaining<=0:return dict(rc=124,s=timeout,out='timeout')
            try:
                out=p.communicate(timeout=min(.5,remaining))[0]
                break
            except sp.TimeoutExpired:guard(8_000_000)
    finally:
        if p.poll() is None:
            os.killpg(p.pid,signal.SIGKILL);p.communicate()
        guard()
    output,sep,data=out.decode(errors='replace').partition('\nDTR_NODES=')
    result=dict(rc=p.returncode,s=round(time.monotonic()-start,4),out=output[-6000:])
    if not sep:return result
    import xml.etree.ElementTree as ET
    try:
        collected,reports,assertions=json.loads(data)
        if len(set(collected))!=len(collected) or set(reports)!=set(collected)-set(exclude):return result
        cases=ET.parse(xml).findall('.//testcase')
        if len(cases)!=len(reports):return result
        nodes={}
        for name,phases in reports.items():
            status='error'
            if [x[0] for x in phases]==['setup','call','teardown'] and phases[0][1]==phases[2][1]=='passed':
                status=phases[1][1]
            elif any(x[1]=='xfail' for x in phases):status='xfail'
            elif any(x[1]=='skipped' for x in phases):status='skipped'
            nodes[name]=status
        if all(x=='passed' for x in nodes.values()) and any(len(case) for case in cases):return result
        result.update(assertions=assertions,nodes=nodes,collected=sorted(collected))
    except (OSError,ValueError,TypeError,AttributeError,IndexError,ET.ParseError):pass
    return result
def check(t):
    d=Path('hidden')/t['id']
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        w=Path(tmp);unpack(t,w)
        old=pytest(w,t['visible'])
        if old['rc'] or old['s']>5:return {'old':old}
        apply(w,(d/'gold.patch').read_text())
        fixed_old=pytest(w,t['visible'])
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        w=Path(tmp);unpack(t,w)
        apply(w,(d/'test.patch').read_text())
        base=pytest(w,t['regression']+load(d/'nodes.json'))
        apply(w,(d/'gold.patch').read_text())
        gold=pytest(w,t['regression']+load(d/'nodes.json'))
        return dict(old=old,base=base,gold=gold,fixed_old=fixed_old)

def freeze_nodes(t,results):
    nodes={k:results[k]['nodes'] for k in ('old','base','gold','fixed_old')}
    if (not nodes['old'] or nodes['old']!=nodes['fixed_old']
        or nodes['base'].keys()!=nodes['gold'].keys()
        or 'failed' not in nodes['base'].values()
        or any(v not in ('passed','skipped','xfail') for k in ('old','gold') for v in nodes[k].values())
        or any(nodes['base'][n] not in (('passed','failed') if v=='passed' else (v,))
               for n,v in nodes['gold'].items())):
        raise RuntimeError(t['id']+' unstable reference nodes')
    save(Path('hidden',t['id'],'expected.json'),nodes)

def editable(name):
    return (name.endswith('.py') and name.startswith(('src/','click/','jinja2/','marshmallow/'))
            and not set(Path(name).parts).intersection({'tests','..','conftest.py'}))

def candidate_patch(w,diff):
    if not diff:return
    if not isinstance(diff,str):raise ValueError('invalid patch')
    data=diff.encode()
    guard(len(data)*2+8192)
    names=sp.check_output(['git','apply','--numstat','-z','-'],cwd=w,stderr=sp.PIPE,input=data).decode()
    paths=[row.split('\t',2)[-1] for row in names.rstrip('\0').split('\0')]
    if not all(editable(p) and (w/p).is_file() and (w/p).resolve().is_relative_to(w) for p in paths):
        raise ValueError('package edits only')
    if sp.check_output(['git','apply','--summary','-'],cwd=w,stderr=sp.PIPE,input=data):
        raise ValueError('no rename, mode, create or delete')
    apply(w,diff)
