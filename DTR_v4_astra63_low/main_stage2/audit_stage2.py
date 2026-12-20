#!/usr/bin/env python3
"""Independent offline entry. Audit runs never import the host transport."""
from common import *
from prepare import load_plan,verify_old,verified_code,amendment_sha
from plan import pool_rows
from verifier import LeanPool,lean_version
from engine import Engine,completion
from replay import reconstruct,affected
from cost_audit import audit_costs
from lean_audit import audit_lean
from stats_format import compare,wire,redacted_input
from operations import operations_a,operations_b
import stats_a,stats_b,platform

class ReadOnly:
    def __init__(self,synthetic):
        self.virtual=synthetic
    def now(self):return time.time()

def seal_evidence(e):
    return sha(dict(plan=e.plan_sha,attempts=[[k,sha(e.ledger.requests[k]),sha(e.ledger.receipts[k]),
               e.ledger.checks[k]['sha'] if k in e.ledger.checks else None] for k in e.ledger.order],
               samples=e.samples,segments=e.segments,B=e.b['sha'] if e.b else None,C=e.c['sha'] if e.c else None,
               rounds={f:sha(e.s.raw(f)) for f in e.s.files('rounds/*.json')},
               stops={f:sha(e.s.raw(f)) for f in e.s.files('quota/stops/*.json')}))

def validate_completion(e,scope):
    if scope=='partial':return
    wave1=scope=='wave1'
    path=completion(e.s,'wave1' if wave1 else 'wave2')
    x=check_sha(e.s.get(path),path)
    require(x['plan']==e.plan_sha and x['B']==e.b['sha'] and x['C']==e.c['sha'] and
        x['formal']==e.committed and x['attempts']==len(e.ledger.order) and
        x['sample_count']==len(e.samples) and x['mode']==e.segments[-1]['mode'] and
        (x['mode']=='wave1')==wave1,'completion token drift')

def certificate_path(s,scope):
    if s.synthetic:return 'audit/synthetic_'+scope+'.json'
    if scope=='wave2':return 'audit/wave2_certification.json'
    return 'audit/'+('wave1_certification' if scope=='wave1' else 'independent_certification')+'.json'

def validate_certificate(s,scope,plan_sha):
    pointer=certificate_path(s,scope)
    cert=check_sha(s.get(pointer),pointer)
    require(cert['ok'] and cert['scope']==scope and cert['plan']==plan_sha and
            cert['synthetic']==s.synthetic and cert['completed']==(scope=='final') and
            cert['partial']==(scope!='final'),'certificate scope')
    if not s.synthetic:
        registered,_=load_plan(s)
        code,head=sha(verified_code(s,registered)),amendment_sha(s)
        if scope=='wave1':
            from prepare import BUDGET_LOCK
            code,head=check_sha(s.get(BUDGET_LOCK),'wave1')['code_sha'],sha(s.raw(BUDGET_LOCK))
        require(cert['source_sha']==code and cert.get('amendment_sha')==head,
                'certificate source chain')
    require(cert['path'].startswith('audit/runs/') and set(cert['layers'])==set(['L1','L2','L3','L4'] if scope=='final' else ['L1','L2','L3']),'certificate layers')
    for rel,digest in cert['files'].items():
        require(rel.startswith(cert['path']+'/') and sha(s.raw(rel))==digest,'audit artifacts changed '+rel)
    for name,k in cert['layers'].items():
        require(sha(s.raw(k['file']))==k['sha'] and s.get(k['file'])['ok'],'failed layer '+name)
    return cert

def validate_wave1(s,plan_sha,c):
    cert=validate_certificate(s,'wave1',plan_sha)
    require(cert['C']==c['sha'] and cert['seats']==8*len(c['body']['screened'])+4320 and
            cert['attempts']==c['body']['attempts'],'wave1 lock certificate')
    return cert

def l4(s,eng,clean,third,entries,cost,save):
    p=eng.plan
    first=stats_a.extract(eng,clean)
    second=stats_b.extract(s)
    save('A_seats.json',wire(redacted_input(first)))
    save('B_seats.json',wire(redacted_input(second)))
    differences=compare(first,second,'raw')
    B=p['statistics']['bootstrap']['B']
    require(B==20000,'bootstrap count changed')
    one=stats_a.summarize(first,p,B)
    other=stats_b.summarize(second,p,B)
    one['operations']=operations_a(eng,cost,third)
    other['operations']=operations_b(s,entries,p)
    differences.extend(compare(one,other,'stats'))
    output=wire(one);output_b=wire(other)
    save('A_tables.json',output)
    save('B_tables.json',output_b)
    require(bool(differences) or canonical(output)==canonical(output_b),'noncanonical comparison')
    return dict(denominator=len(first),passed=len(first) if not differences else 0,
        anomalies=len(differences),unknown=0,difference_rows=len(differences),diagnostics=differences,
        seat_hash_A=sha(first),seat_hash_B=sha(second),bootstrap_A=one['bootstrap_sha'],bootstrap_B=other['bootstrap_sha'],
        table_sha_A=sha(output),table_sha_B=sha(output_b),B=B,n=one['screen']['N'],repeats=one['repeat']['n'])

def audit(s,p,inputs,qs,scope,workers=None):
    synthetic=s.synthetic
    if not synthetic and 'expansion' in p and scope!='partial':
        from expand_stage2 import require_clearance
        require_clearance(s)
    mode='wave1' if scope=='wave1' else 'wave2'
    eng=Engine(s,p,inputs,qs,mode,ReadOnly(synthetic),None)
    start=iso()
    run=f'audit/runs/{time.time_ns()}-{scope}'
    s.directory(run,exclusive=True)
    files={};layers={}
    source=sha(p.get('code',{}) if synthetic else verified_code(s,p))
    amendment=amendment_sha(s)
    env=dict(python=platform.python_version(),platform=platform.system(),lean='synthetic' if synthetic else p['lean'])
    def save(name,data):
        path=run+'/'+name
        s.put(path,data)
        files[path]=sha(s.raw(path))
        return path
    def layer(number,name,detail,begin):
        good=not detail['anomalies']
        report=dict(ok=good,scope=scope,partial=scope!='final',synthetic=synthetic,source_sha=source,
            evidence_sha=digest,plan=eng.plan_sha,started=begin,ended=iso(),audit_runtime=env,**detail)
        f=save(number+'_'+name+'.json',report)
        layers[number]=dict(file=f,sha=files[f])
        require(good,number+' disagreements '+str(detail['anomalies']))
    stage='L1';digest=None
    try:
        eng.restore(validate=False)
        if not synthetic:require(p['objects']==verify_old(),'old objects changed')
        digest=seal_evidence(eng)
        jobs=[]
        first=reconstruct(eng,scope,jobs)
        validate_completion(eng,scope)
        if scope=='wave2':
            require(eng.segments[-1]['mode']=='wave2','expected split completion')
            validate_wave1(s,eng.plan_sha,eng.c)
        layer('L1','inputs',first,start)
        stage='L2';t=iso()
        cost=audit_costs(eng,scope)
        layer('L2','costs',cost,t)
        stage='L3';t=iso()
        if workers is not None:
            require(synthetic,'test pool is restricted to synthetic stores')
            third,entries,clean=audit_lean(eng,jobs,workers)
        elif jobs or cost['smokes']:
            require(not synthetic and lean_version()==p['lean'],'clean Lean environment')
            with LeanPool() as fresh:
                third,entries,clean=audit_lean(eng,jobs,fresh)
        else:
            third,entries,clean=audit_lean(eng,jobs,None)
        save('L3_manifest.json',entries)
        layer('L3','lean',third,t)
        if scope=='final':
            stage='L4';t=iso()
            fourth=l4(s,eng,clean,third,entries,cost,save)
            layer('L4','diff',fourth,t)
            require(fourth['n']==72 and fourth['repeats']==12 and fourth['table_sha_A']==fourth['table_sha_B'],'final population')
        require(synthetic or (sha(verified_code(s,p))==source and amendment_sha(s)==amendment),'audit source drift')
        require(seal_evidence(eng)==digest,'input drift during audit')
        cert=dict(scope=scope,partial=scope!='final',ok=True,completed=scope=='final',synthetic=synthetic,
            started=start,ended=iso(),path=run,files=dict(files),layers=layers,plan=eng.plan_sha,
            source_sha=source,amendment_sha=amendment,evidence_sha=digest,version=VERSION,runtime=env,model=MODEL,effort='low',
            B=eng.b['sha'] if eng.b else None,C=eng.c['sha'] if eng.c else None,
            screened=len(eng.snaps),prefix_cohorts=first['prefix_cohorts'],seats=first['seats'] if 'seats' in first else 0,attempts=cost['attempts'],
            positives=third['positive'],rechecks=third['rechecked'],coverage=first['coverage'],
            negative_not_sampled=third['not_sampled'],unknown_extra=cost['unknown'],
            exceptions=[x['sample']['key'] for x in eng.samples if x['exception']],
            stop_records=s.files('quota/stops/*.json'),table_sha=fourth['table_sha_A'] if scope=='final' else None)
        s.put(run+'/certification.json',sealed(cert))
        if scope!='partial':
            pin=certificate_path(s,scope)
            if s.has(pin):
                old=validate_certificate(s,scope,eng.plan_sha)
                require(old['evidence_sha']==digest and old['table_sha']==cert['table_sha'],'new audit conflicts with earlier certification')
            else:
                if scope=='final':
                    for label,item in layers.items():
                        s.write('audit/'+Path(item['file']).name,s.raw(item['file']))
                s.put(pin,sealed(cert))
            validate_certificate(s,scope,eng.plan_sha)
        return cert
    except BaseException as problem:
        detail=str(problem)[:500]
        key=next((k for k in eng.ledger.order if k in detail),None)
        broader=affected(eng.ledger,key) if key else list(eng.ledger.order)
        if not key:broader=sorted(set(broader)|{p.name for p in s.path('calls').iterdir()})
        save('EXCEPTION.json',dict(ok=False,completed=False,partial=True,scope=scope,layer=stage,source_sha=source,
            evidence_sha=digest,started=start,ended=iso(),reason=detail,first=key,affected=broader,
            freeze='all dependent trajectories and statistics pending independent disposition',synthetic=synthetic))
        raise

def main():
    parser=Parser(description='Offline audit. Never dispatches.',allow_abbrev=False)
    parser.add_argument('--scope',choices=('partial','wave1','wave2','final'),required=True)
    parser.add_argument('--stats-both',action='store_true')
    a=parser.parse_args()
    require(a.stats_both==(a.scope=='final'),'use --stats-both only and always with final')
    s=Store()
    with s.lock():
        p,inputs=load_plan(s)
        c=audit(s,p,inputs,pool_rows(p),a.scope)
        print(a.scope,'OK · partial',c['partial'],'· seats',c['seats'],'·',c['path'])

if __name__=='__main__':sys.exit(command(main))
