"""Compare research files to in-memory configuration. Never emit any secret.
Ancillary dependencies (.venv, third-party Mathlib, compressed source archives,
upstream binary caches) are outside the research product.
"""
from pathlib import Path
import sys,os,json,re
R=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(R/'src'))
import desk
def inventory():
    for root in ['src','tests','docs','analysis','logs','figures','data','history','qa']:
        for p in (R/root).rglob('*'):
            if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts:yield p
    for p in (R/'lean_env').iterdir():
        if p.is_file() and not p.is_symlink() and p.suffix!='.tgz':yield p
    for p in R.iterdir():
        if p.is_file() and not p.is_symlink() and p.name!='SHA256SUMS':yield p
    for name in ('GATE1_5_BRIEF.md','PROGRESS.md','GATE1_5_CLOSED'):
        p=R.parent/name
        if p.exists():yield p
def test():
    key=desk.config().encode()
    if len(key)<10:raise RuntimeError('unable to verify configuration')
    hits=0;copies=0;n=0
    tokens=re.compile(rb'(?i)(?:\bBearer[ \t]+[a-zA-Z0-9_/-]{16,}|\bsk-[a-zA-Z0-9_-]{22,}|\b(?:api_key|access_token|refresh_token)\s*[=:]\s*["\x27]?[A-Za-z0-9_-]{28,})')
    for p in inventory():
        if p.name=='private_scan.json':continue
        n+=1;raw=p.read_bytes()
        hits+=int(key in raw)
        if p.parent==R.parent or p.relative_to(R).parts[0] in ['logs','analysis','docs','figures'] or p.suffix=='.md':
            copies+=int(bool(tokens.search(raw)))
    del key
    if hits or copies:raise RuntimeError('review needed: output suppressed')
    out=dict(project_files_scanned=n,active_secret_matches=hits,credential_patterns_in_reports_logs=copies,
             scope='project scripts, logs, model requests, snapshots, data, local Lean and reports, excluding external package trees and binary archives')
    (R/'analysis/private_scan.json').write_text(json.dumps(out,indent=2)+'\n')
    print('checks passed',n,'files, sensitive matches',hits,copies)
if __name__=='__main__':test()
