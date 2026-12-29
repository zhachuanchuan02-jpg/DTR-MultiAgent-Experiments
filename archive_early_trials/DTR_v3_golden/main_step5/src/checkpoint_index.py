"""Quality checks and SHA-256 manifest, for this suspended checkpoint only."""
from checkpoint_audit import *
from archive import digest
def validate():
    stop=check()
    for q in ['data/plan.json','data/selection.json']:
        require(fhash(ROOT/q)==stop['plan' if q.endswith('plan.json') else 'schedule'],'SHA lost')
    for name,h in read(DATA/'plan.json')['body']['sources'].items():require(digest(ROOT/name)==h,'source drift '+name)
    for policy in ('echo_amendment','io_read_limit','matcher_boundary','empty_policy','cooldown_policy','two_cases'):
        j=EV/(policy+'.json');require(fhash(j)==(EV/(policy+'.sha256')).read_text().split()[0],'amendment hash')
        for name,h in read(j)['files'].items():require(digest(ROOT/name)==h,'amendment source')
    require(isolation.check_old()=={'DTR_v3_golden':111,'probe_run':333},'legacy stat')
    require(not (ROOT/'MAIN_STEP5_CLOSED').exists() and not (EV/'inference_complete.json').exists(),'wrong final marker')
    require(not read(OUT/'NetworkDenial.json')['final'] and not read(OUT/'NetworkDenial.json')['network_calls'],'denial')
    require(read(OUT/'MainStep5Audit.json')['negative']['unexpected_success']==0,'negative audit')
    require(read(OUT/'DualStatistics.json')['differences']==0 and read(OUT/'BillingAudit.json')['token_differences']==0,'different paths')
    require(read(BASE/'control/checked.json')['differences']==0 and read(BASE/'control/prior.json')['authorization']=='PENDING','prior')
    for f in ['InputIsolation','BillingAudit','MainStep5Audit','DualStatistics','Resources','Traffic']:
        path=ANA/(f+'.json');require(fhash(path)==fhash(OUT/path.name) and read(path)['status']=='INTERIM','unfinished artifact')
    progress=rows(LOG/'progress.jsonl')
    for i in range(0,151,25):require(any(z['done']==i and z['prefix']==320 for z in progress),'missing milestone')
    for x in read(OUT/'PlotQA.json')['plots']:
        for fmt in ('png','pdf'):
            path=FIG/('interim_'+x['name']+'.'+fmt)
            require(fhash(path)==x[fmt] and not x['text_overlaps'] and not x['outside'] and not x['missing_glyphs'],'plot quality')
    docs=[V3/'MAIN_STEP5_REPORT.md',V3/'STAGE3_PRIOR_PLAN.md',ROOT/'PROGRESS.md',ROOT/'README.md',BASE/'PROVIDER_PAUSE.md',BASE/'STAGE3_CANDIDATE.md']
    found=0
    for path in docs:
        s=path.read_text()
        require(not any(val in s for val in ('None','NaN','TODO','null','\ufffd','TBD','????')),'template leftovers '+path.name)
        for href in re.findall(r'!?\[[^\]\n]*\]\(([^)\n]+)\)',s):
            if href.startswith('1+'):continue
            if '/' not in href and '.' not in href:continue
            link=path.parent/href
            require(link.resolve().is_relative_to(V3) and (link.is_file() or link.resolve()==ROOT/'SHA256SUMS'),'missing local reference '+href)
            found+=1
        count=None
        for l in s.splitlines():
            if not l.startswith('|'):count=None;continue
            if count is None:count=l.count('|')
            require(count==l.count('|'),'broken table '+path.name)
    print('checked documents',len(docs),'local links',found)
    require(read(BASE/'audit/resume_boundary.json')['pending_hash']==fhash(OUT/'missing_seats.csv')==fhash(ANA/'missing_seats.csv') and len(csvrows(OUT/'missing_seats.csv'))==506,'missing list')
    require(read(OUT/'BillingAudit.json')['supplement']['sha']==fhash(BASE/'audit/delayed_settlement.json'),'receipt of delayed debit')
    blocks=[t for t in rows(LOG/'lean_jobs.jsonl') if t.get('recovery')]
    require(len(rows(V/'request_replay.jsonl'))==22208 and len(rows(V/'open_requests.jsonl'))==12,'requests')
    require(len(rows(V/'certified.jsonl'))==11584 and len(read(V/'unscored_evidence.json')['records'])==6,'verdicts')
    require(len(csvrows(OUT/'calls.csv'))==22312 and len(csvrows(OUT/'missing.csv'))==44,'rows')
    require(sum(int(x['missing']) for x in csvrows(OUT/'all_arms.csv'))==506,'unfilled')
    require(sum(int(x['total_tokens']) for x in csvrows(OUT/'all_questions.csv'))==57699492,'signed token totals')
    require(all(t['recovery'] for t in blocks),'response binding')
    return docs
def archive():
    docs=validate()
    wal=LOG/'main.sqlite-wal'
    require(not wal.exists() or wal.stat().st_size==0,'uncommitted WAL data')
    db=sqlite3.connect((LOG/'main.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    require(db.execute('pragma integrity_check').fetchone()[0]=='ok' and db.execute('select n,f,total from totals').fetchone()==(22214,98,57699492),'database cannot stand alone')
    db.close()
    files=set(docs[:4])|{ROOT/t for t in ['py','DISPATCH_STOPPED','PROTOCOL.md']}
    for d in ('data','evidence','lean_env','control','analysis','audit','figures','logs','src','checkpoint_22214'):
        for p in (ROOT/d).rglob('*'):
            if p.is_symlink() or not p.is_file() or p.suffix in ('.lock','.tmp','.pyc') or 'home' in p.parts or 'tmp' in p.parts:continue
            if p in (wal,LOG/'main.sqlite-shm'):continue
            require(not p.name.endswith(('-wal','-shm')),'unknown journal')
            require(not p.name.startswith('.env') and p.name!='auth.json','restricted content')
            files.add(p)
    require(set(docs)<=files,'document scope')
    body=''.join(digest(p)+'  '+os.path.relpath(p,ROOT)+'\n' for p in sorted(files))
    index=ROOT/'SHA256SUMS'
    index.write_text(body)
    require(index.is_file() and index.read_text()==body,'manifest missing')
    # Restrict the scan to our own generated artifacts. No profile or credential path.
    found=0
    pattern=re.compile(rb'(?i)(?:\bsk-[A-Za-z0-9_-]{22,}|\bbearer[ \t]+[A-Za-z0-9_.-]{18,}|STEP_THESIS_API_KEY\s*=\s*[\"\x27]?[A-Za-z0-9_-]{12,})')
    for p in files:
        if p.suffix not in ('.txt','.json','.jsonl','.sqlite','.csv','.md','.log','.py'):continue
        with p.open('rb') as stream:
            cap=b''
            while buf:=stream.read(1024*1024):
                x=cap+buf
                if pattern.search(x):found+=1;break
                cap=x[-200:]
    print('credential-pattern hits',found,'indexed',len(files),'files',digest(index))
    require(not found,'inspect redaction')
if __name__=='__main__':archive()
