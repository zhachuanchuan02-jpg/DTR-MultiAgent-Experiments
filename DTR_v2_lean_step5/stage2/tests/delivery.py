"""Offline final-package consistency check. Default invocation is read-only."""
import os,sys,math,re,json,struct
from pathlib import Path
from collections import Counter
from common import *
sys.addaudithook(lambda ev,args:require(not ev.startswith('socket.'),'local verification only'))
from tables import table
from seal_plan import archival
from prior import guard
from closeout import blocked
from design import pinned
from report_numbers import check as report_numbers
P=ROOT.parent;A=ROOT/'analysis';C=ROOT/'checks';D=ROOT/'data'
ROOT_OUTPUTS=['STAGE2_CLOSED','STAGE2_REPORT.md','PRIOR_WHOM_WHEN.md','STAGE2_PROGRESS.md']
CHECKSUM=P/'STAGE2_SHA256SUMS'
def paths():
    dest=[P/p for p in ROOT_OUTPUTS]
    dest.extend(p for p in ROOT.rglob('*') if p.is_file()and p.name!='.DS_Store' and all(
        k not in p.parts for k in ['.plotconfig','__pycache__','tmp','.git']))
    return sorted(dest,key=lambda k:str(k.relative_to(P)))
def publication():
    figures=read(A/'render_checks.json')
    assert len(figures['files'])==12 and figures['source']==fhash(A/'statistics_a.json')
    assert figures['canvas_overflow']==0
    for name,h in figures['files'].items():
        path=ROOT/'figures'/name;assert fhash(path)==h
        if name.endswith('.png'):
            assert min(struct.unpack('>II',path.read_bytes()[16:24]))>=1500
        elif name.endswith('.pdf'):assert path.read_bytes().startswith(b'%PDF')
        else:assert '<svg' in path.read_text()[:1024] and '</svg>' in path.read_text()[-200:]
    assert (P/'STAGE2_PROGRESS.md').resolve()==(ROOT/'PROGRESS.md').resolve()
    assert 'STAGE2_CLOSED' in (P/'STAGE2_PROGRESS.md').read_text()
    matrix=read(A/'matrix_check.json')
    assert matrix['ok'] and matrix['external_resources']==0 and matrix['cells']==384
    assert matrix['sha256']==fhash(ROOT/'figures/family_browser.html')
    assert matrix['filters']==dict(all=36,diff=4,flip=4,loss=2,rep=12,rescue=2,strict=3)
    refs=0
    for path in [P/n for n in ROOT_OUTPUTS[1:3]]+[ROOT/'README.md',ROOT/'PROGRESS.md']+sorted((ROOT/'docs').glob('*ADDENDUM.md'))+[ROOT/'docs/COMPARATORS.md']:
        body=path.read_text()
        assert body.strip()and not re.search(r'(?i)\b(TODO|TBD|placeholder)\b|待填|【占位|待补数',body)
        for v in re.findall(r'\]\(([^)\n]+)\)',body):
            if v.startswith(('https://','http://','#')):continue
            link=(path.parent/v.split('#')[0])
            # The index references itself before exclusive creation. Final verification requires it.
            if link.resolve()==CHECKSUM and not CHECKSUM.exists() and sys.argv[1:]==['--seal']:
                refs+=1
                continue
            assert link.exists(),(path.name,v)
            refs+=1
    assert len(set(re.findall(r'\!\[[^\]]*\]\(stage2/figures/([^)]*\.png)\)',(P/'STAGE2_REPORT.md').read_text())))==4
    return refs
def numeric():
    a=read(A/'account.json');x=read(A/'Stage2Audit.json');s=read(A/'statistics_a.json')
    assert x['ok']and x['expected']==x['verified']==x['hash_matched']==x['type_matched']==x['checkpoint_reconciled']
    assert x['verified']==len(x['items'])and all(v['match']for v in x['items'])
    assert not (x['illegal_axioms'] or x['sorry']or x['admit']or x['disagreements'])
    assert all(set(z['axioms'])<={'propext','Quot.sound','Classical.choice'} for z in x['items'])
    assert read(A/'LocalSafety.json')['matches']==0
    assert read(A/'MeterRecheck.json')['ok'] and read(A/'path_check.json')['ok']
    prior=read(A/'prior/check.json')
    assert prior['ok']and prior['source']==fhash(A/'prior/prior.json')
    assert prior['decisions']==60 and prior['predictions']==2304
    a1=read(C/'FinalAccount.json')
    assert a1['forward']==a1['reverse'] and a1['differences']==0 and a1['forward']['valid']==a['success']
    assert a['max_at_risk']<270 and a['project_guarded']<=300
    assert len(table(A/'calls.csv'))==a['success']==5448
    arms=table(A/'cost_by_arm.csv')
    assert len(arms)==454
    assert abs(sum(float(t['amount_cny'])for t in arms)-a['stage_including_tail'])<.00001
    assert s['n']==36 and s['repeats']==12 and s['seed']==20261214 and s['boot']==20000
    assert len(table(A/'intervals.csv'))==len(s['dist'])==read(A/'DualStatistics.json')['measures']
    assert len(table(A/'decomposition.csv'))==144 and len(table(A/'resampling.csv'))==96
    # Integer-only checksum of the primary result, using full-proof CLI receipts alone.
    sol={r['event'].rsplit('_',3)[0] for r in x['items']if r['event'].endswith('_full')}
    qs=[r['id']for r in read(D/'selected.json')]
    pri=[]
    for k in [0,4]:
        vals=[(int(q+'_on2'in sol)-int(q+'_on'+str(k)in sol))for q in qs]
        cnt=Counter(vals);w=cnt[1];m=cnt[1]+cnt[-1]
        t=s['mcnemar'][str(k)]
        assert (w,m-w,cnt[0])==(t['wins'],t['losses'],t['ties'])
        pp=1-sum(math.comb(m,i)for i in range(w))/2**m
        assert pp==t['right'];pri.append(pp)
    assert max(pri)==s['primary']
    assert len(table(A/'exposures.csv'))==48
    return dict(valid=a['success'],certified=x['verified'],metrics=len(s['dist']),primary=max(pri))
def audit():
    cl=guard()
    assert blocked()==read(A/'ClosedEntryTests.json')
    a=archival();assert a==[88,757,916]
    plan=pinned();assert cl['plan']==sha(plan)
    lock=read(D/'replay_lock.json')
    assert all(fhash(ROOT/k)==h for k,h in lock['pins'].items())
    for base in [0,1,9,18,27,36,-1]:
        z=read(C/('close.json'if base<0 else f'checkpoint_{base:02d}.json'))
        assert z['ok']and z['archive']==a and z['r3_checks']==280
        assert z['bill_diff']==z['off_new_cards']==z['arm_violations']==z['misrejected']==0
        assert all(fhash(C/k)==h for k,h in z['files'].items())
        if base in (9,18,27,36):assert read(C/f'balance_{base:02d}.json')['ok']
    assert cl['prefixes']==70 and cl['main']==36 and cl['redraws']==12 and cl['suffix_arms']==384
    all_inputs=read(C/'FinalInputs.json')
    assert all_inputs['matched']==all_inputs['requests']==5448
    assert len(all_inputs['items'])==454
    for run in all_inputs['items']:
        assert run['run_sha']==fhash(ROOT/'logs/runs'/run['id']/(run['arm']+'.json'))
    assert (ROOT/'STAGE2_CLOSED').read_bytes()==(P/'STAGE2_CLOSED').read_bytes()
    res=numeric();res.update(report_numbers());res.update(archive=a,local_links=publication(),gate='STAGE2_CLOSED')
    print('Gate 2 local integrity checks passed',res)
def main():
    assert __debug__ and sys.argv[1:]in ([],['--seal'])
    audit()
    names=paths()
    manifest=''.join(fhash(p)+'  '+str(p.relative_to(P))+'\n'for p in names)
    if sys.argv[1:]==['--seal']:
        with CHECKSUM.open('x')as f:f.write(manifest)
        CHECKSUM.chmod(0o400)
    assert manifest==CHECKSUM.read_text()
    print('Verified',len(names),'files. Manifest SHA-256',fhash(CHECKSUM))
if __name__=='__main__':main()
