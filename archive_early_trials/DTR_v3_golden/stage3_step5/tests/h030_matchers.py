"""Regression on a read-only snapshot. All newly played artifacts are temporary."""
import sys
def offline(ev,args):
    if ev.startswith('socket.'):raise PermissionError('network forbidden')
    if ev=='open' and str(args[0]).split('/')[-1] in {'.zshrc','.env','auth.json'}:
        raise PermissionError('credentials forbidden')
sys.addaudithook(offline)
import contextlib,copy,sqlite3,tempfile,shutil
from common import *
from lean_tests import closed,reject
import verifier as V, protocol, replay, ledger

ARCHIVE=ROOT/'offline/h030'
BASE=ARCHIVE/'checkpoint'
INDEX='c298e8577d0b88ac16a1f4aa5846a13ca4324fcf5c7edf8395c452974b835324'
def snapshot(folder):
    idx=ARCHIVE/'live_before.sha256'
    require(fhash(idx)==INDEX,'unknown checkpoint')
    files={n[5:]:h for h,n in (line.split('  ',1) for line in idx.read_text().splitlines())}
    require(len(files)==5346 and files=={p.relative_to(folder).as_posix():fhash(p)
        for p in folder.rglob('*') if p.is_file() and not p.is_symlink()},'snapshot changed')
    return len(files)

def fixture(w):
    term='{(m, n) : ℕ × ℕ | m = n}'
    q=V.seal(dict(binders='',opens='',args=[],goal=f'({term}) = ({term})'))
    q['type_hash']=w.static(q)['type_hash']
    fact=w.verify(q,'exact ⟨rfl, trivial⟩',{},('L33',f"({q['goal']}) ∧ True"))
    require(fact['ok'],'tuple lemma')
    card=dict(id='L33',decl_sha=q['decl_sha'],items=fact['items'])
    claim=w.verify(q,'exact And.left L33',{'L33':card})
    require(claim['ok'] and claim['semantic']==['L33'],'tuple proof')
    claim['exact_decl']=q['decl_sha']
    x=claim['proofs'][-1]
    require(x['forallKernel'] is True and x['type_hash']!=x['base_type_hash']==q['type_hash'],'matcher not exercised')
    bare=w.verify(q,'rfl')
    require(bare['ok'] and bare['proofs'][-1]['type_hash']==q['type_hash'],'plain signature')
    bare['exact_decl']=q['decl_sha']
    # Still provable after changing both sets, but it is no longer the pinned target.
    changed=dict(q,goal=q['goal'].replace('m = n','m < n'))
    reject(w.verify,changed,'rfl')
    changed=V.seal(changed)
    reject(w.verify,changed,'rfl')
    reject(w.verify,changed,'have _h := L33\nrfl',{'L33':dict(card,decl_sha=changed['decl_sha'])})
    wrong=V.seal(dict(q,goal=q['goal'].replace('m = n','m < n',1)))
    require(not w.verify(wrong,'exact And.left L33',{'L33':dict(card,decl_sha=wrong['decl_sha'])})['ok'],'changed predicate')
    return q,claim,bare

def audit_fixture(w,q,claim,bare):
    require(w.certify(q,claim)['base_type_hash']==q['type_hash'],'audit base')
    legacy=copy.deepcopy(bare)
    del legacy['proofs'][-1]['base_type_hash']
    w.certify(q,legacy)
    for key,value in [('type_hash',q['type_hash']),('base_type_hash','0'),('forallKernel',False),('base_type_hash',None)]:
        bad=copy.deepcopy(claim)
        if value is None:del bad['proofs'][-1][key]
        else:bad['proofs'][-1][key]=value
        reject(w.certify,q,bad)
    bad=copy.deepcopy(bare)
    bad['proofs'][-1]['type_hash']='0'
    reject(w.certify,q,bad)
    reject(w.certify,dict(q,goal=q['goal'].replace('m = n','m < n',1)),claim)
    # A forged lock shared by q and the recorded base still fails the fresh Lean check.
    bad=copy.deepcopy(claim)
    bad['proofs'][-1]['base_type_hash']='0'
    reject(w.certify,dict(q,type_hash='0'),bad)

def replay_completed(folder,attempts,qs,assigned):
    blocks={(p.parent.name,p.stem) for p in (folder/'data/blocks').glob('*/*.json')}
    rp=replay.Replay(folder,[x for x in attempts if (x['p'],x['arm']) in blocks])
    states={p:rp.play(q,'prefix',[],None)[0] for p,q in qs.items()}
    for p,z in assigned.items():
        for a in z['order']:
            if (p,a) in blocks:rp.play(qs[p],a,z['actions'][a],states[p])
    report=rp.finish()
    report.update(suffixes=len(blocks)-len(states))
    return report,states

def cache_only(dest,qs,last):
    # Exercise the actual resume/cache logic. No network adapter is constructed.
    class Recorded:
        live=False
        def meter(self):return dict(last)
    class NoNewWave(ledger.Writer):
        def wave(self,*args):raise AssertionError('would repurchase an existing seat')
    for d in ('request','answer'):shutil.copytree(BASE/d,dest/d)
    for f in ('run.sqlite','baseline.json'):shutil.copyfile(BASE/f,dest/f)
    return NoNewWave(dest,Recorded(),qs)

def run():
    files=snapshot(BASE)
    with contextlib.closing(ledger.sqlitefile(BASE/'run.sqlite')) as db:
        db.row_factory=sqlite3.Row
        require(db.execute('PRAGMA integrity_check').fetchone()[0]=='ok','ledger integrity')
        attempts,meters,batches=ledger.recorded(db,BASE)
    require(len(attempts)==2107 and sum(x['status']=='ok' for x in attempts)==2100
            and sum(x['status']=='failed' for x in attempts)==7,'wrong ledger')
    assigned=read(BASE/'data/selection.json')['assigned']
    qs=read(DATA/'questions.json')
    q=qs['H030']; arm='Reset4'
    diag=read(ARCHIVE/'diagnosis.json')
    require(q['type_hash']==diag['base']=='2198606076' and q['decl_sha']==diag['decl'],'wrong H030 lock')
    pending={('H030',arm),('H031','Random2')}
    with tempfile.TemporaryDirectory(dir=ROOT/'offline') as tmp:
        dest=Path(tmp).resolve()
        def skip(path,names):
            return [a for a in names if Path(path).parent.name=='rounds' and (Path(path).name,a) in pending]
        shutil.copytree(BASE/'data',dest/'data',ignore=skip)
        before,states=replay_completed(dest,attempts,qs,assigned)
        require((before['prefixes'],before['suffixes'],before['seats'])==(80,120,2080),'legacy coverage')
        print('Legacy replay',before,flush=True)
        path=Path('data/rounds/H030/Reset4')
        shutil.copytree(BASE/path,dest/path)
        used=[]
        def cached(p,a,r,requests):
            require((p,a,r)==('H030',arm,5) and not used,'unexpected dispatch')
            answers=[]
            for i,request in enumerate(requests,1):
                sid=2095+i
                x=attempts[sid-1]
                require((x['id'],x['p'],x['arm'],x['r'],x['i'],x['status'])==(sid,p,a,r,i,'ok')
                        and x['request']==canonical(request) and sha(request)==x['reqsha'],'unbound reply')
                answers.append(json.loads(x['answer']))
                used.append(sid)
            found=writer.dispatch([(p,a,r,requests)])[0]
            require(found==answers,'cache did not return exact receipts')
            return found
        with contextlib.closing(cache_only(dest,qs,meters[-1])) as writer, V.Pool(1) as pool:
            writer.start()
            require((writer.ok,writer.failed,len(writer.cache))==(2100,7,2100),'ledger restoration')
            synth=pool.call(fixture).result()
            args=(q,arm,assigned['H030']['actions'][arm],states['H030'],pool,cached,dest)
            _,doc=protocol.play(*args)
            require(protocol.play(*args)[1]==doc,'non-idempotent resume')
            require(writer.count==2107 and writer.nb==len(batches),'new send intent')
        closed(pool.pids)
        events=doc['events'][-4:]
        verdict=[e['verified'] for e in events]
        require(used==[2096,2097,2098,2099] and verdict==[True,False,True,True],'r5 verdict')
        print('Cached receipts',used,'full verdicts',verdict,flush=True)
        after,_=replay_completed(dest,attempts,qs,assigned)
        require((after['suffixes'],after['seats'])==(121,2092),'combined replay')
        checked=[]
        with V.AuditWorker() as audit:
            pid=audit.proc.pid
            audit_fixture(audit,*synth)
            for sid,e,d in zip(used,events,diag['results']):
                require(d['id']==sid and d['accepted']==e['verified'] and e['round']==5,'diagnosis mismatch')
                for kind in ('full','lemma'):
                    claim=e[kind]
                    if not claim or not claim['ok']:continue
                    result=audit.certify(q,claim)
                    local=claim['proofs'][-1]['type_hash']
                    require(result['reports'][-1]['type_hash']==local and result['forallKernel'] is True,'audit drift')
                    if kind=='full':
                        require(local==d.get('proof_type',q['type_hash']) and
                                result['base_type_hash']==claim['proofs'][-1]['base_type_hash']==q['type_hash'],'base drift')
                    checked.append(dict(id=sid,kind=kind,type_hash=local,base_type_hash=result.get('base_type_hash')))
            # Check every old successful DtrGoal with the independent checker.
            # Do not retrofit or synthesize base_type_hash in legacy claims.
            legacy=dependent=0
            for path in sorted((BASE/'data/blocks').glob('*/*.json')):
                old=read(path)
                for event in old['events']:
                    if not event['verified']:continue
                    claim=event['full']
                    require('base_type_hash' not in claim['proofs'][-1],'unexpected legacy format')
                    audit.certify(qs[old['p']],claim)
                    legacy+=1
                    dependent+=int(len(claim['items'])>1)
                    if legacy%50==0:print('Certified legacy goals',legacy,flush=True)
            require((legacy,dependent)==(271,78),'legacy certificates')
        closed([pid])
    require(snapshot(BASE)==files,'checkpoint changed')
    put(ROOT/'offline/h030_tests.json',dict(status='PASS',protected_index=INDEX,files=files,
        ledger=fhash(BASE/'run.sqlite'),legacy=before,combined=after,diagnosis=diag,
        cached=used,restored_ok=2100,new_waves=0,verdict=verdict,certified=checked,legacy_goals_certified=legacy,legacy_with_dependencies=dependent,
        synthetic_negative_cases=11,all_workers_reaped=True,network_calls=0,credential_reads=0))
    print('PASS independent certificates',len(checked),'workers reaped, checkpoint unchanged',flush=True)
if __name__=='__main__':run()
