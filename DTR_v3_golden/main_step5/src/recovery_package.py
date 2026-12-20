"""Archive the reconstruction with a separate index. Never writes the sealed main experiment index."""
from recovery_preserve import *
import re,stat
from pathlib import PurePosixPath
INDEX=OUT/'SHA256SUMS'
MARKER=ROOT/'DISPATCH_STOPPED'
DEST=ROOT/'work/receipt_recovery/partial_recovery.zip'
def require_partial():
    require(read(MARKER)['temporary'] and not read(MARKER)['gate'],'wrong marker')
    require(all(not x.exists() for x in [ROOT/'MAIN_STEP5_CLOSED',EV/'inference_complete.json',LOG/'main.sqlite']),'task has changed')
    require(fhash(MARKER)==read(OUT/'StopTest.json')['marker'],'unexpected marker')
    require(fhash(ROOT/'SHA256SUMS')==read(OUT/'Preservation.json')['historical_index'],'old index')
    require(not read(OUT/'Preservation.json')['claims_final'] and check_old()=={'DTR_v3_golden':111,'probe_run':333},'seals')
def samples():
    root_members={target(i['member']) for i in csvrows(OUT/'surviving_inventory.csv')}
    require(len(root_members)==8129,'snapshot')
    extra=set((ROOT/'src').glob('recovery_*.py'))|{ROOT/'RECOVERY_STATUS.md',ROOT/'work/HANDOFF.md',
        LOG/'stops.jsonl',LOG/'lean_exceptions.jsonl',SNAP,SNAP.parent/'after_path_loss.json'}
    for r in (OUT,OLD):
        extra.update(x for x in r.rglob('*') if x.is_file() and x!=INDEX)
    return sorted(root_members|extra)
def safe(path):
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(V3),'not a regular member')
    rel=os.path.relpath(path,ROOT)
    require(not rel.startswith('../') or rel in ('../MAIN_STEP5_REPORT.md','../STAGE3_PRIOR_PLAN.md'),'not main evidence')
    require(all(x not in ('auth.json','.env','.git') and not x.startswith('.env.') for x in path.parts) and '\n' not in rel and '\\' not in rel,'unsafe entry')
    require(not rel.endswith('.tmp'),'staging incomplete')
    return rel
def checksum():
    require_partial();require((OUT/'PartialReview.json').is_file(),'incomplete scope description')
    entries=samples();require(len(entries)==len(set(map(safe,entries))),'duplicate name')
    buf=''.join(fhash(p)+'  '+safe(p)+'\n' for p in entries)
    INDEX.write_text(buf)
    print('Partial (not Gate) SHA-256 entries',len(entries),'digest',fhash(INDEX))
def package():
    require_partial()
    wanted={line[66:]:line[:64] for line in INDEX.read_text().splitlines()}
    require(set(wanted)=={safe(p) for p in samples()},'manifest members changed')
    require(all(fhash(ROOT/k)==v for k,v in wanted.items()),'unverified content')
    # The two parent reports are always reached under archive-root, never ../ extraction names.
    wanted[safe(INDEX)]=fhash(INDEX)
    def arc(k):
        return k[3:] if k.startswith('../') else 'main_step5/'+k
    def verify(dest):
        with zipfile.ZipFile(dest,'r') as z:
            require(len(z.namelist())==len(wanted) and len(set(z.namelist()))==len(wanted),'archive coverage')
            require(all('..' not in PurePosixPath(k).parts and not k.startswith('/') for k in z.namelist()),'unsafe archive path')
            require(z.testzip() is None,'zip CRC mismatch')
            for k,v in wanted.items():require(hashlib.sha256(z.read(arc(k))).hexdigest()==v,'archive byte mismatch')
    if not DEST.exists():
        temp=DEST.with_suffix('.staging')
        require(not temp.exists(),'review prior archive stage')
        with zipfile.ZipFile(temp,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=5) as z:
            for k in sorted(wanted):
                z.write(ROOT/k,arc(k),compress_type=zipfile.ZIP_STORED if k.endswith(('.zip','.png','.pdf')) else zipfile.ZIP_DEFLATED)
        verify(temp);os.replace(temp,DEST);DEST.chmod(0o400)
    verify(DEST)
    digest=fhash(DEST)
    DEST.with_suffix('.zip.sha256').write_text(digest+'  '+str(DEST.relative_to(ROOT))+'\n')
    print('Separate verified recovery archive',len(wanted),'members',DEST.stat().st_size,'bytes',digest)
if __name__=='__main__':{'index':checksum,'zip':package}[sys.argv[1]]()
