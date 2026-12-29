"""Read-only proof that the surviving snapshot, plan, archive and independent stop remain intact."""
from recovery_finance import *
import zipfile
SNAP=ROOT/'work/receipt_recovery/intact_before_repair.zip'
def target(name):
    raw=Path(name)
    require(not raw.is_absolute() and '..' not in raw.parts and raw.name not in ('auth.json','.env') and not raw.name.startswith('.env.'),'unsafe name')
    if raw.parts[0]=='stage_reports':
        if raw.name in ('MAIN_STEP5_REPORT.md','STAGE3_PRIOR_PLAN.md'):return V3/raw.name
        require(len(raw.parts)==2 and raw.name in ('py','PROGRESS.md','PROTOCOL.md','README.md','SHA256SUMS','DISPATCH_STOPPED'),'snapshot root')
        return ROOT/raw.name
    require(raw.parts[0] in ('analysis','data','audit','evidence','src','control','lean_env','figures'),'unexpected root')
    f=ROOT/raw;require(f.resolve().is_relative_to(ROOT.resolve()),'escape')
    return f
def run():
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists() and not (EV/'inference_complete.json').exists(),'wrong task state')
    expected='8c2c3569f5b2bbf88b02a4530c001fe0e89fb6315f0512e37214c352dbdd0564'
    require(fhash(SNAP)==expected,'changed first snapshot')
    counts=Counter();files=[];H=index()
    with zipfile.ZipFile(SNAP) as z:
        require(z.testzip() is None and len(set(z.namelist()))==len(z.namelist())==8129,'zip integrity')
        for name in z.namelist():
            path=target(name)
            digest=hashlib.sha256(z.read(name)).hexdigest()
            require(path.is_file() and fhash(path)==digest,'surviving evidence changed: '+name)
            counts[name.split('/')[0]]+=1
            files.append(dict(member=name,live_path=os.path.relpath(path,ROOT),sha256=digest))
    table(OUT/'surviving_inventory.csv',files)
    require(sum(counts.values())==8129 and counts['data']==7919,'lost member')
    old=check_old();require(old=={'DTR_v3_golden':111,'probe_run':333},'sealed metadata')
    idx=read(OUT/'IndexCoverage.json')
    restored=csvrows(OUT/'recovered_index.csv');missing=csvrows(OUT/'missing_index.csv')
    orig=set(H);names={r['path'] for r in restored};absent={r['path'] for r in missing}
    require(not names&absent and len(names)+len(absent)==len(restored)+len(missing),'index overlap')
    for r in restored:
        require(fhash(OUT/'verified_legacy'/r['path'])==r['sha']==H[r['path']],'nonidentical recovered content')
    for name in orig-names-absent:
        path=ROOT/name
        require(fhash(path)==H[name],'historical content changed')
    require(len(names)==idx['recovered'] and len(absent)==idx['changed_or_missing'] and len(orig)==idx['total']==8143,'index totals')
    require(read(OUT/'StopTest.json')['marker']==fhash(ROOT/'DISPATCH_STOPPED'),'dispatch guard changed')
    summary=dict(gate=False,stage3_called=False,coverage='after loss, before partial checks',
        zip_sha256=expected,crc_failures=0,matched=len(files),groups=dict(counts),sealed_metadata=old,registry_sha256=fhash(OUT/'surviving_inventory.csv'),
        historical_index=fhash(ROOT/'SHA256SUMS'),historical_verified=len(orig-absent),historical_coverage=fhash(OUT/'IndexCoverage.json'),
        unrecovered=len(absent),claims_final=False,utc=utctime())
    put(OUT/'Preservation.json',summary)
    print('Surviving snapshot CRC and live matches',len(files),'historic matches',len(orig-absent),'old metadata',old)
if __name__=='__main__':run()
