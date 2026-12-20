"""Reconstruct the original read-only imports in main_step5 only. No calls or downloads."""
from common import *
import shutil,subprocess
TC=Path('/Users/chen/.elan/toolchains/leanprover--lean4---v4.33.1')
ML=ROOT/'runtime_mount'
BOOT=ML/'project'/'main'/'lean_env'
LIB=ML/'DTR_v2_lean_step5'/'lean_env'/'mathlib'
def extract():
    require(not (ROOT/'MAIN_STEP5_CLOSED').exists() and not LIB.exists(),'already present')
    root=Path('/Users/chen/.cache/mathlib')
    other=V2/'lean_env/parts'
    found={};traces=set();duplicate=0;formats=[]
    for tag,d in [('user_cache',root),('replacement_parts',other)]:
        for p in sorted(d.glob('*.ltar')):
            require(not p.is_symlink() and re.fullmatch(r'[0-9a-f]{16}\.ltar',p.name),'archive name')
            raw=p.read_bytes();h=hashlib.sha256(raw).hexdigest()
            dest=raw[12:].split(b'\x00',1)[0].decode()
            require(raw[:4]==b'LTR3' and not Path(dest).is_absolute() and '..' not in Path(dest).parts and Path(dest).parts[0]=='.lake' and dest.endswith('.trace'),'trace path')
            if p.name in found:
                require(found[p.name][1]==h,'archive disagreement')
                duplicate+=1
            else:require(dest not in traces,'conflicting cache versions')
            traces.add(dest)
            found[p.name]=(p,h,dest,tag)
    require(len(found)==len(traces)==8690 and duplicate==434 and './.lake/build/lib/lean/Mathlib.trace' in traces,'incomplete imports')
    LIB.mkdir(parents=True)
    entries=[{'archive':n,'sha256':h,'trace':dest,'origin':tag} for n,(p,h,dest,tag) in sorted(found.items())]
    table(EV/'runtime_imports.csv',entries)
    start=utctime()
    print('extracting isolated read-only cache inputs',len(found),'identical duplicate files',duplicate,flush=True)
    with (LOG/'runtime_extract.log').open('w') as log:
        proc=subprocess.run([TC/'bin/leantar','--jobs','4','-d','-'],cwd=LIB,text=True,
            input=''.join(str(t[0].resolve())+'\n' for t in found.values()),stdout=log,stderr=subprocess.STDOUT,env={'PATH':'/bin:/usr/bin','HOME':str(ROOT/'work'),'TMPDIR':str(ROOT/'tmp')})
    require(proc.returncode==0,'archive extraction error')
    require(all((LIB/x).is_file() and (LIB/x).with_suffix('.olean').is_file() for x in traces),'missing olean')
    put(EV/'runtime_cache.json',dict(archive_count=len(found),duplicates_identical=duplicate,distinct_modules=len(traces),utc_begin=start,utc_end=utctime(),
        inputs_sha=fhash(EV/'runtime_imports.csv'),mathlib=fhash(LIB/'.lake/build/lib/lean/Mathlib.olean'),lean=fhash(TC/'bin/lean'),leantar=fhash(TC/'bin/leantar'),
        model_calls=0,downloads=0,location=str(LIB.relative_to(ROOT)),source=fhash(Path(__file__))),locked=True)
    print('standalone cache ready')
def enable():
    import fcntl
    locks=[(LOG/name).open('r') for name in ('invocation.lock','dispatch.lock')]
    for f in locks:fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
    require(not (ROOT/'MAIN_STEP5_CLOSED').exists() and not (ROOT/'DISPATCH_STOPPED').exists(),'not eligible')
    s=ROOT/'lean_env'
    require(not BOOT.exists() and not s.is_symlink() and s.is_dir() and not ML.is_symlink(),'already installed')
    require(read(EV/'runtime_cache.json')['source']==fhash(Path(__file__)) and (LIB/'.lake/build/lib/lean/Mathlib.olean').exists(),'unverified reconstruction')
    original=ROOT/'checkpoint_22214/pre_resume/main_step5/lean_env'
    fixed=[t.name for t in original.iterdir() if t.is_file()]
    require(len(fixed)==5 and all(fhash(original/n)==fhash(s/n) for n in fixed),'launcher changed')
    BOOT.parent.mkdir(exist_ok=True,parents=True)
    s.rename(BOOT)
    try:
        s.symlink_to(BOOT.relative_to(ROOT),target_is_directory=True)
        require(s.resolve()==BOOT and (BOOT/'../../../DTR_v2_lean_step5/lean_env/mathlib').resolve()==LIB,'isolation')
        version=subprocess.check_output([s/'runlean','--version'],env={'PATH':'/bin:/usr/bin'},text=True).strip()
        require('version 4.33.1' in version and all(fhash(original/n)==fhash(s/n) for n in fixed),'binary/launcher mismatch')
    except BaseException:
        if s.is_symlink():s.unlink()
        BOOT.rename(s);raise
    put(EV/'runtime_location.json',dict(utc=utctime(),source=fhash(Path(__file__)),cause='Original external Mathlib import directory disappeared. Reuse identical local .ltar inputs in an isolated relative layout.',
        launcher_files={name:fhash(s/name) for name in sorted(fixed)},runtime=version,target=str(BOOT.relative_to(ROOT)),stored=fhash(EV/'runtime_cache.json'),
        prior_directory_written=False,paid=0),locked=True)
    print('isolated runtime',version,'unchanged launcher files',len(fixed))
if __name__=='__main__':{'extract':extract,'enable':enable}[sys.argv[1]]()

