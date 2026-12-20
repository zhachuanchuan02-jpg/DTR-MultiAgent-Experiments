"""Final local-file and digest handoff, after all research artefacts are frozen."""
import hashlib,json,re,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from private_scan import inventory,R
from check_brief import check_brief
def check():
    if not __debug__:raise RuntimeError('assertions required')
    check_brief()
    files=sorted(set(p.relative_to(R) for p in inventory() if '.tmp' not in p.name))
    md=[p for p in files if p.suffix.lower()=='.md']
    links=0
    for p in md:
        doc=(R/p).read_text()
        for url in re.findall(r'\]\(([^)\n]+)\)',doc):
            if url.startswith(('https://','http://','#','mailto:')):continue
            target=((R/p).parent/url.split('#')[0]).resolve()
            assert target.exists(),(p,url)
            links+=1
    for name in ('README.md','PROGRESS.md','GATE1_BRIEF.md','GATE1_CLOSED','analysis/gate_checks.json','analysis/private_scan.json','figures/gate1_prefix.png'):
        assert Path(name) in files
    report=(R/'GATE1_BRIEF.md').read_text()
    data=json.loads((R/'analysis/account.json').read_text())
    assert all(v in report for v in ['Stage 2','Gate 1','11/14','三','24','300','270',format(data['highwater_delta'],'.4f')])
    assert all(o not in report for o in ('TODO','TBD','PLACEHOLDER','{{','}}}'))
    assert json.loads((R/'analysis/gate_checks.json').read_text())['offline_consistency']
    assert not json.loads((R/'analysis/private_scan.json').read_text())['active_secret_matches']
    digest=''.join(hashlib.sha256((R/p).read_bytes()).hexdigest()+'  '+str(p)+'\n' for p in files)
    manifest=R/'SHA256SUMS'
    if manifest.exists() and '--seal' not in sys.argv:assert manifest.read_text()==digest
    elif '--seal' in sys.argv:manifest.write_text(digest)
    print('research files',len(files),'local links',links,'documents',len(md),'index',hashlib.sha256(digest.encode()).hexdigest())
if __name__=='__main__':check()
