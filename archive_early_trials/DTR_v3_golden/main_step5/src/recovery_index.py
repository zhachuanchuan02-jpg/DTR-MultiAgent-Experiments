"""Recover only byte-identical prior evidence from redundant project copies.
A verified subset is not an old ledger, a released ranking, or a Gate.
"""
from recovery_barriers import *
import shutil
SOURCE=ROOT/'SHA256SUMS'
PRIOR=OUT/'verified_legacy'
def locate():
    require(fhash(SOURCE)=='03b38cced2fa52f213b7fe8290a67e55496a034b920f084f13fd53bb92c7d893','index not original')
    originals={name:d for row in SOURCE.read_text().splitlines() for d,name in [row.split('  ',1)]}
    known=defaultdict(list)
    for d in [ROOT/'work/pause_22312',ROOT/'work/pause_22311',ANA,FIG,AUDIT,ROOT/'control',EV,ROOT/'src',V3/'MAIN_STEP5_REPORT.md',V3/'STAGE3_PRIOR_PLAN.md',OUT/'candidate_rebuilt',DR,OUT/'knowledge_review',OUT/'reproduced_22214']:
        if not d.exists():continue
        for f in (d.rglob('*') if d.is_dir() else [d]):
            if not f.is_file() or f.name.startswith('.') or f.name in ('auth.json',) or f.is_symlink() or f.suffix in ('.tmp','.lock'):continue
            if f.name in ('output.jsonl','input.jsonl','stderr.log') and not (f.parent/'process.json').exists() and not f.is_relative_to(OUT/'reproduced_22214'/'bit_identical'):continue
            known[fhash(f)].append(f)
    recover=[];missing=[];ok=Counter()
    for name,h in originals.items():
        f=ROOT/name
        require((name in ('../MAIN_STEP5_REPORT.md','../STAGE3_PRIOR_PLAN.md') or f.resolve().is_relative_to(ROOT)) and not f.name.startswith('.env') and f.name!='auth.json','bad member')
        if f.is_file() and fhash(f)==h:
            ok['unchanged']+=1;continue
        if h in known:
            s=known[h][0]
            dest=PRIOR/name
            require(dest.resolve().is_relative_to(PRIOR.resolve()),'outside evidence destination')
            dest.parent.mkdir(exist_ok=True,parents=True)
            if not dest.exists():
                shutil.copyfile(s,dest);dest.chmod(0o400)
            require(fhash(dest)==h,'nonidentical copy')
            ok['recovered']+=1
            recover.append(dict(path=name,sha=h,source=os.path.relpath(s,ROOT)))
        else:
            missing.append(dict(path=name,sha=h,condition='different' if f.exists() else 'absent'))
            ok['changed_or_missing']+=1
    require(sum(ok.values())==8143,'count')
    table(OUT/'recovered_index.csv',recover,['path','sha','source'])
    table(OUT/'missing_index.csv',missing,['path','sha','condition'])
    put(OUT/'IndexCoverage.json',dict(status='PARTIAL',original_index=fhash(SOURCE),**dict(ok),retained=ok['unchanged']+ok['recovered'],total=8143,
      required_unavailable=[f for f in ['logs/main.sqlite','logs/cost.jsonl','logs/lean_jobs.jsonl'] if any(y['path']==f for y in missing)],gate=False))
    print('index',dict(ok),Counter(y['path'].split('/')[0] for y in missing))
if __name__=='__main__':locate()

