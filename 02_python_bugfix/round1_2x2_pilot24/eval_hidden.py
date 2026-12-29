from run_code_2x2 import ARMS,RUN,digest,pool_digest
from common import *

def exact_pass(result,reference):
    expected={n:'passed' for n,v in reference.items() if v=='passed'}
    return bool(expected and result['rc']==0 and result.get('collected')==sorted(reference)
                and result.get('nodes')==expected)

def test_sources(w):
    import hashlib
    return {str(p.relative_to(w)):hashlib.sha256(p.read_bytes()).digest()
            for p in (w/'tests').rglob('*.py') if not p.is_symlink()}

def evaluate(t,row):
    d=Path('hidden')/t['id']
    score={}
    references=load(d/'expected.json')
    for key in ('visible','regression'):
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            w=Path(tmp);unpack(t,w)
            try:candidate_patch(w,row['diff'])
            except (ValueError,sp.CalledProcessError):return dict(visible=False,regression=False,invalid=True)
            args=t[key]
            if key=='regression':
                apply(w,(d/'test.patch').read_text())
                args=args+load(d/'nodes.json')
            baseline=references['old' if key=='visible' else 'gold']
            before=test_sources(w)
            r=pytest(w,args,secure=True,exclude=[n for n,v in baseline.items() if v!='passed'])
            if r['rc']==-6 or 'sandbox_apply:' in r['out'] or 'sandbox-exec:' in r['out']:raise RuntimeError('sandbox unavailable')
            score[key]=exact_pass(r,baseline) and before==test_sources(w)
            score[key+'_rc']=r['rc']
            score[key+'_s']=r['s']
    return score

def main():
    guard()
    frozen=load(RUN/'frozen.json')
    rows=frozen['rows'];tasks=load('pool24.json')[:len(rows)]
    if (not rows or digest(rows)!=frozen['sha256'] or pool_digest(tasks)!=frozen['pool']
        or set(rows)!={t['id'] for t in tasks}
        or any(set(r)!={'senior',*ARMS} or any(r[a]['source']!=digest(r['senior']) for a in ARMS) for r in rows.values())):
        raise RuntimeError('incomplete or altered freeze')
    if len(rows)!=load(RUN/'plan.json')['count']:raise RuntimeError('partial batch')
    scores={}
    for t in tasks:
        k=t['id'];scores[k]={}
        for arm,row in rows[k].items():
            guard(8_000_000)
            scores[k][arm]=dict(evaluate(t,row),patch=bool(row['diff']),asset=bool(row['facts'].get('diff')))
    save('hidden/scores.json',dict(sha256=frozen['sha256'],scores=scores))
if __name__=='__main__':main()
