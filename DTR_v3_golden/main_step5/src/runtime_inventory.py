"""Independent digest list of the actual .olean, .olean.private, .olean.server and IR imports.
No source downloads, modification or fallback outside this project.
"""
from common import *
from restore_runtime import LIB,BOOT,TC
def run():
    index=EV/'runtime_modules.sha256'
    require((ROOT/'lean_env').resolve()==BOOT and (LIB/'.lake').resolve().is_relative_to(ROOT) and LIB==LIB.resolve(),'mount escaped project')
    rt=read(EV/'runtime_cache.json')
    require(rt['inputs_sha']==fhash(EV/'runtime_imports.csv') and rt['lean']==fhash(TC/'bin/lean'),'input digest')
    rootidx=read(EV/'runtime_location.json')
    require(len(rootidx['launcher_files'])==5 and all(fhash(ROOT/'lean_env'/name)==h for name,h in rootidx['launcher_files'].items()),'binary interface')
    before=read(EV/'offline_tests.json');after=read(EV/'recheck_runtime/offline_tests.json')
    require(len(before['static'])==320 and before['static']==after['static'],'static input')
    paths=[]
    for row in csvrows(EV/'runtime_imports.csv'):
        src=LIB/row['trace']
        paths.extend([src.with_suffix(ext) for ext in ['.olean','.olean.private','.olean.server','.ir']])
    require(len(set(paths))==len(paths)==4*rt['distinct_modules'],'unexpected paths')
    lines=[];size=0
    for path in sorted(paths):
        require(path.is_file() and not path.is_symlink(),'compiled module')
        with path.open('rb') as f:
            h=hashlib.sha256()
            while block:=f.read(1024*1024):h.update(block);size+=len(block)
        lines.append(h.hexdigest()+'  '+str(path.relative_to(ROOT))+'\n')
    output=''.join(lines)
    if index.exists():require(index.read_text()==output,'compiled imports changed')
    else:
        with index.open('x') as f:f.write(output)
        index.chmod(0o400)
    put(EV/'runtime_inventory.json',dict(sha256=fhash(index),files=len(paths),compiled_bytes=size,code=fhash(Path(__file__)),source=fhash(EV/'runtime_location.json'),qa=fhash(EV/'recheck_runtime/comparison.json')),locked=True)
    print('compiled module artifacts verified',len(paths),'bytes',size)
if __name__=='__main__':run()

