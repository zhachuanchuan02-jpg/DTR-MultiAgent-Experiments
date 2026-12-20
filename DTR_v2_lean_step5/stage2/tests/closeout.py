"""Seal Stage 2 evidence. No dispatch mode is implemented. Only a final read-only cost snapshot."""
from design import *
import sys,os,subprocess,spending,desk,transport,run
from unittest.mock import patch
from seal_plan import archival
import recover,host_wait
from pathlib import Path
def meter_end():
    assert STOP.exists()and not CLOSED.exists()and not (PRIOR/'STAGE2_CLOSED').exists()
    assert read(STOP)['reason']=='schedule complete'
    b=rows(spending.BILLS)
    if b[-1]['label']!='Stage2_end':
        assert b[-1]['label']=='suffix_end'
        recover.extended_meter('Stage2_end')
    info=spending.readout()
    spending.status(info,len(rows(spending.LEDGER)),'封账完成，最后独立复核')
    print('Final meter. High water',str(info['high']),'valid',info['dc']['success_calls'])
def blocked():
    assert CLOSED.exists() and desk.locked()
    def run_entry(mode):
        with patch.object(sys,'argv',['run.py',mode]):run.main()
    def attempt(prefix):return spending.Guard(prefix).__enter__()
    def batch():return spending.Guard('suffix').batch(None,'on0',1,[])
    def bind():return spending.Guard('suffix').bind(None,'on0')
    def initialized_retry_batch():
        # The adapter takes the number of ledger entries before invoking its guarded parent.
        # Give it a real initialized ledger without invoking its (also blocked) context manager.
        g=recover.VerifiedGuard('suffix')
        g.ledger=rows(spending.LEDGER)
        return g.batch(None,'on0',1,[])
    tests={'slow host adapter':host_wait.resume,'transport adapter':recover.resume,'transport Guard':lambda:recover.VerifiedGuard('suffix').__enter__(),
        'transport batch':initialized_retry_batch,'run prefix':lambda:run_entry('prefix'),'run suffix':lambda:run_entry('suffix'),
        'Guard prefix':lambda:attempt('prefix'),'Guard suffix':lambda:attempt('suffix'),
        'Guard.bind':bind,'Guard.batch':batch,'armored':lambda:spending.armored({}),
        'take':lambda:spending.take(object(),{}),'transport.send':lambda:transport.send({},None),
        'desk.request inference':lambda:desk.request({},permit=object())}
    observed=[]
    with patch.object(desk,'config',side_effect=AssertionError('credential method reached'))as trap:
        for name,t in tests.items():
            try:t()
            except RuntimeError as e:assert 'Stage 2 closed' in str(e);observed.append(name)
            else:raise AssertionError(name)
        trap.assert_not_called()
    return dict(ok=True,attempts=len(observed),blocked=observed,credentials_accessed=0,network_requests=0)
def scan():
    # Only compare bytes in private process memory. Do not record the value, a digest of it or its length.
    secret=desk.config().encode()
    paths=[]
    for p in ROOT.rglob('*'):
        if p.is_symlink()or not p.is_file():continue
        if p.stat().st_size>200_000_000:raise RuntimeError('unexpected large artifact')
        if secret in p.read_bytes():raise RuntimeError('artifact safety gate')
        paths.append(p)
    return dict(ok=True,files_scanned=len(paths),matches=0,stage='preclosure')
def finish():
    assert __debug__ and not CLOSED.exists()and not (PRIOR/'STAGE2_CLOSED').exists() and STOP.exists()
    assert read(STOP)['reason']=='schedule complete'
    assert rows(spending.BILLS)[-1]['label']=='Stage2_end'
    a=read(A/'account.json');c=read(A/'Stage2Audit.json');t=read(A/'DualStatistics.json');s=read(A/'statistics_a.json')
    x=read(ROOT/'checks/close.json');q=read(D/'selected.json');att=read(D/'attempts.json')
    assert s['n']==len(q)and (s['n']==36 or len(att)==108)
    assert s['repeats']==sum(r['repeat']for r in pinned()['design']['slots'][:len(q)])
    if len(q)==36:assert s['repeats']==12
    assert len(read(D/'split.json')['order'])==8*(len(q)+s['repeats'])
    assert a['success']==12*len(att)+96*(len(q)+s['repeats'])
    assert a['project_peak']<=270 and a['project_guarded']<=300 and a['max_at_risk']<270
    assert c['ok']and c['expected']==c['verified']==x['cumulative_verified'] and c['disagreements']==c['admit']==c['sorry']==0 and not c['illegal_axioms']
    assert t['ok'] and t['disagreements']==0 and t['graph_nodes']==c['expected']
    assert all(fhash(A/i)==j for i,j in t['sha256'].items())
    scope=[0]+[n for n in [1,9,18,27,36]if n<=len(q)]
    if len(q)not in scope:scope.append(len(q))
    for u in scope:
        r=read(ROOT/'checks'/f'checkpoint_{u:02d}.json')
        assert r['ok']and (u==0 or r['split']==fhash(D/'split.json'))
        assert all(fhash(ROOT/'checks'/k)==v for k,v in r['files'].items())
    assert x['ok'] and read(A/'path_check.json')['ok'] and read(A/'MeterRecheck.json')['ok']
    assert x['rebuilt_requests']==a['success']and x['bill_diff']==x['misrejected']==0
    assert all(fhash(ROOT/k)==v for k,v in read(D/'replay_lock.json')['pins'].items())
    wait=read(D/'host_schedule.json')
    assert all(fhash(ROOT/f)==v for f,v in wait['sources'].items())
    verify=archival();secret_check=scan()
    put(A/'LocalSafety.json',secret_check,locked=True)
    files=['analysis/'+p for p in ['Stage2Audit.json','DualStatistics.json','account.json','MeterRecheck.json','path_check.json','LocalSafety.json','intervals.csv']]
    files+=['data/plan.json','data/replay_lock.json','data/host_schedule.json','data/split.json','checks/close.json','logs/batches.jsonl','logs/billing.jsonl','DISPATCH_STOPPED']
    rec=dict(closed=True,phase='STAGE2_CLOSED',utc=utctime(),dispatch='disabled',authorized_next_stages=[],model='step-5',
        receipts=a['success'],failed=a['failed'],prefixes=len(att),main=len(q),redraws=s['repeats'],suffix_arms=8*(len(q)+s['repeats']),
        cash_project=a['project_peak'],project_with_tail=a['project_including_tail'],project_guarded=a['project_guarded'],closed_archives=verify,
        plan=sha(pinned()),pins={f:fhash(ROOT/f)for f in files})
    put(CLOSED,rec,locked=True);put(PRIOR/'STAGE2_CLOSED',rec,locked=True)
    tests=blocked();put(A/'ClosedEntryTests.json',tests,locked=True)
    info=spending.readout();spending.status(info,len(rows(spending.LEDGER)),'STAGE2_CLOSED · 已关闸，待 Gate 2 评审')
    print('STAGE2_CLOSED',rec['main'],rec['redraws'],rec['receipts'],'paid access blocked',tests['attempts'])
def final():
    assert STOP.exists()and not CLOSED.exists()
    meter_end()
    n=len(read(D/'selected.json'))
    for cmd in [['tests/checkpoint.py',str(n),'--close'],['src/amounts.py'],['tests/windowcheck.py'],['tests/disagreement.py','--prepare']]:
        subprocess.run([sys.executable,'-B','-u',*cmd],cwd=ROOT,check=True)
if __name__=='__main__':
    assert len(sys.argv)==2 and __debug__
    if sys.argv[1]=='audit':final()
    elif sys.argv[1]=='close':finish()
    elif sys.argv[1]=='test':print(blocked())
