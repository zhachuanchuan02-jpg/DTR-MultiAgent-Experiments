"""Offline Lean preflight. Use from stage3_step5 with Python -B."""
import os,sys,json
from pathlib import Path
sys.dont_write_bytecode=True
def offline(event,args):
    if event.startswith('socket.'):raise RuntimeError('offline')
sys.addaudithook(offline)
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from verifier import Worker,Pool,AuditWorker,seal,version,sha,require,check_target,AX,canonical
from protocol import parse

def closed(pids):
    for pid in pids:
        try:os.kill(pid,0)
        except ProcessLookupError:continue
        raise RuntimeError('worker still active')

def reject(fn,*args):
    try:fn(*args)
    except ValueError:return True
    raise RuntimeError('expected rejection')
def fixture(w):
    q=seal(dict(binders='(n : ℕ)',goal='n = n',opens='',args=['n'],type_hash='3181628533'))
    check_target(q)
    require(w.static(q)['ok'],'good statement')
    positive=[];negative=[]
    def checked(name,claim):
        require(claim['ok'],name)
        a=claim['items'][-1]
        claim['exact_decl']=sha(f"theorem {a['name']} {a['binders']} : {a['goal']} := by")
        claim.pop('seconds')
        positive.append((name,claim))
    for j,s in enumerate(['rfl','by rfl',':= by\n  rfl',':= by\n  have hx : n = n := by rfl\n  exact hx']):
        checked('full-'+str(j),w.verify(q,parse('PROOF\n'+s)['proof']))
    f=w.verify(q,'simp',{},('L11','n + 0 = n'))
    checked('side',f)
    visible={'L11':dict(id='L11',decl_sha=q['decl_sha'],items=f['items'])}
    v=w.verify(q,'exact L11',visible)
    checked('dependency',v)
    require(v['semantic']==['L11'],'missing semantic dependency')
    for src in ['exact L11',':= by sorry',':= by\n  admit','by native_decide','exact DtrLemma11','exact True.intro',
                'rfl\n#eval 0','rfl\naxiom x : False','rfl\nPROOF\n','rfl\nPROOF\n:= by exact False.elim',':= by := by rfl','byevil']:
        r=w.verify(q,parse('PROOF\n'+src)['proof'])
        require(not r['ok'],'negative')
        negative.append(dict(case=sha(src),diagnostic=sha(r['error'])))
    for st in ['sorry','admit']:
        r=w.raw(dict(extra='',mode='verify',items=[dict(name='DtrGoal',binders='',goal='False',body='  '+st)]))
        require(not r['ok'],'kernel placeholder')
        negative.append(dict(case=sha(st),diagnostic=sha(r['error'])))
    reject(check_target,dict(q,goal='True'))
    reject(w.static,dict(q,type_hash='1'))
    reject(w.verify,dict(q,type_hash='2'),'rfl')
    require(not w.verify(q,'simp',{'L11':visible['L11']},('L11','True'))['ok'],'duplicate fact name')
    return q,positive,negative
def matcher_case(w):
    cases=[
      '{(a,b,c,d) : ℝ × ℝ × ℝ × ℝ | a + c = b - d}',
      'Set.ncard {⟨A,B⟩ : Finset ℕ × Finset ℕ | A.card = B.card}',
      'Set.Infinite {(x,y) : ℕ × ℕ | x < y}',
      '{(u,v) : ℕ × ℕ | u^2 + v^2 = 55}']
    records=[]
    for val in cases:
        q=seal(dict(binders='',goal=f'({val}) = ({val})',opens='',args=[]))
        q['type_hash']=w.static(q)['type_hash']
        r=w.verify(q,'rfl')
        require(r['ok'],'tuple fixture failed')
        r['exact_decl']=q['decl_sha']
        records.append((q,r))
    return records
def run():
    cases=[('PROOF\n:= by\n  rfl','rfl'),('PROOF: := by rfl','rfl'),('PROOF\nby rfl','rfl'),('PROOF\nby\n    rfl','rfl'),
           ('PROOF\n:=by\n  exact True.intro','exact True.intro'),('PROOF\n:= byevil',':= byevil'),('PROOF\nrfl\nPROOF\n',''),
           ('PROOF\nrfl\nPROOF\n:= by\n  exact False.elim','exact False.elim'),('PROOF\nhave h := by trivial\nexact h','have h := by trivial\nexact h'),
           ('PROOF\n:= by := by rfl',':= by rfl'),('**PROOF**： := by\r\n  rfl','rfl'),('PROOF\nrfl','rfl'),('NOTE\n:= by rfl',''),('PROOF\n:= by','')]
    for j,(s,t) in enumerate(cases):require(parse(s)['proof']==t,'parser case '+str(j))
    qs=json.load((ROOT/'data/questions.json').open())
    require(list(qs)==[f'H{i:03d}' for i in range(1,81)],'unexpected question order')
    checks={}
    v=version()
    print('Parser',len(cases),v,flush=True)
    with Pool(3) as pool:
        synthetic=pool.call(fixture)
        futures={p:pool.call(Worker.static,q) for p,q in qs.items()}
        for p,fut in futures.items():
            r=fut.result()
            require(r['ok'] and r['type_hash']==qs[p]['type_hash'] and r['forallKernel'],'locked statement '+p)
            checks[p]=dict(type_hash=r['type_hash'],decl_sha=qs[p]['decl_sha'],forallKernel=True)
        q,positive,negative=synthetic.result()
    closed(pool.pids)
    print('Worker static',len(checks),'verified',len(positive),'rejected',len(negative),flush=True)
    facts=[]
    with Pool(1,audit=True) as audit:
        for name,claim in positive:
            x=audit.call(AuditWorker.certify,q,claim).result()
            facts.append(dict(fixture=name,sha=sha(claim),certificate=x))
        bad=dict(positive[0][1],exact_decl='0'*64)
        audit.call(lambda w:reject(w.certify,q,bad)).result()
        case=dict(scope='',tag='independent',spec='True',header='theorem DtrAuditHeader : (True) ↔ (True) := Iff.rfl\n',
                  names=['DtrGoal'],code='theorem DtrGoal : True := trivial\n')
        require(audit.call(AuditWorker.transact,case).result()['ok'],'independent positive')
        extra=[dict(spec='False'),dict(code='axiom foreignAx : True\ntheorem DtrGoal : True := foreignAx\n'),
               dict(code='theorem DtrGoal : True := foreignAx\n'),dict(code='theorem DtrGoal : True := by sorry\n')]
        for patch in extra:
            require(not audit.call(AuditWorker.transact,dict(case,**patch)).result()['ok'],'changed original target')
    closed(audit.pids)
    out=dict(version=v,worker_count=3,parser_cases=len(cases),fixtures_passed=len(positive),fixtures_rejected=len(negative),
             tamper_cases=5,independent_extra_rejections=len(extra),static=checks,independent_positives=facts,
             known_negative=negative,all_workers_reaped=True,network_calls=0)
    path=ROOT/'offline/lean_tests.json'
    tmp=path.with_suffix('.tmp');tmp.write_text(canonical(out)+'\n');tmp.replace(path)
    print('Independent positives checked',len(facts),'all workers reaped; network calls 0',flush=True)
if __name__=='__main__':run()
