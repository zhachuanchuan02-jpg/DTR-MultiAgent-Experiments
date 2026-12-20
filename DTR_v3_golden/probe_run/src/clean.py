"""All accepted positive instances are replayed. No deduplication of equal scripts."""
from base import *
import subprocess,sys,collections
AX={'propext','Classical.choice','Quot.sound'}
def invoke():
    tasks=rows(AUDIT/'clean_jobs.jsonl')
    cases=[x['case'] for x in tasks]
    require(len(tasks)==read(AUDIT/'replay.json')['positive_candidates'],'positive count')
    tests=[dict(tag='f.ok',scope='',spec='∀ (n : ℕ), n = n',code='theorem DtrGoal (n : ℕ) : n = n := by\n  rfl\n',names=['DtrGoal']),
           dict(tag='f.bad',scope='',spec='False',code='theorem DtrGoal : False := by\n  sorry\n',names=['DtrGoal']),
           dict(tag='f.other',scope='',spec='False',code='theorem DtrGoal : True := by\n  trivial\n',names=['DtrGoal']),
           dict(tag='f.foreign',scope='',spec='True',code='axiom alien : True\ntheorem DtrGoal : True := alien\n',names=['DtrGoal']),
           dict(tag='f.leak',scope='',spec='True',code='theorem DtrGoal : True := alien\n',names=['DtrGoal'])]
    qs=read(DATA/'precommit.json')['body']['questions']
    for case in tests+cases:
        if case['tag'].startswith('f.'):
            binders='(n : ℕ)' if case['tag']=='f.ok' else ''
        else:binders=qs[case['tag'].split('.')[0]]['binders']
        pre='∀ '+binders+', ' if binders else ''
        require(case['spec'].startswith(pre),'spec binder mismatch')
        goal=case['spec'][len(pre):]
        case['header']='theorem DtrAuditHeader '+binders+' : ('+goal+') ↔ ('+goal+') := Iff.rfl\n'
    name=AUDIT/'clean_input.jsonl' 
    name.write_text(''.join(canonical(t)+'\n' for t in tests+cases))
    begin=utctime();print('clean run start',begin,'instances',len(cases),flush=True)
    lean=ROOT/'lean_env/runlean'
    env=dict(PATH='/bin:/usr/bin',HOME=str(ROOT/'lean_env/home'),TMPDIR=str(ROOT/'lean_env/tmp'),LANG='en_US.UTF-8')
    version=subprocess.check_output([lean,'--version'],env=env,text=True).strip()
    require('4.33.1' in version,'lean release')
    with name.open('rb') as inp,(AUDIT/'clean_output.jsonl').open('wb') as out,(AUDIT/'clean_stderr.log').open('wb') as err:
        result=subprocess.run([lean,'--run','Certify.lean'],cwd=lean.parent,stdin=inp,stdout=out,stderr=err,env=env,timeout=7200)
    require(result.returncode==0,'clean process failed')
    put(AUDIT/'clean_pass.json',dict(begin=begin,end=utctime(),lean=version,source_sha=fhash(ROOT/'lean_env/Certify.lean'),input_sha=fhash(name),
                                    output_sha=fhash(AUDIT/'clean_output.jsonl'),proof_count=len(cases)))
def check():
    docs=rows(AUDIT/'clean_output.jsonl');tasks=rows(AUDIT/'clean_jobs.jsonl')
    checks=docs[:5];cert=docs[5:]
    require([c['ok'] for c in checks]==[True,False,False,False,False],'independent fixtures')
    require(len(cert)==len(tasks),'clean count')
    failures=[];counts=collections.Counter();ax=collections.Counter();deps=[]
    for t,d in zip(tasks,cert):
        c=t['case'];tag=c['tag']
        require(tag==d['tag'],'order')
        if not d['ok']:
            failures.append((tag,d.get('reason','')[:150]))
            continue
        require(d['literalHeader'] and d['forallKernel'],'signature cross-check')
        require(len(d['reports'])==len(t['expected']),'missing report')
        for x,y in zip(d['reports'],t['expected']):
            require(x['name']==y['name'] and x['type_hash']==y['type_hash'] and set(x['axioms'])==set(y['axioms'])<=AX and x['deps']==y['deps'],'proof mismatch '+tag)
        last=d['reports'][-1]
        ax.update(last['axioms'])
        counts[tag.split('.')[-1]]+=1
        counts[tag.split('.')[1]]+=1
        if last['deps']:deps.append(dict(tag=tag,deps=last['deps']))
    if failures:print('clean failures',len(failures),failures[:5])
    require(not failures,'investigate rejected certificates')
    result=dict(accepted=len(cert),full=counts['full'],lemma=counts['lemma'],prefix=counts['prefix'],suffix=len(cert)-counts['prefix'],
       declaration_match=len(cert),type_match=len(cert),axiom_use=dict(ax),nonstandard=0,unresolved=0,fixtures=5,all_instances=True,forall_kernel=len(cert),literal_theorem_type=len(cert),forall_with_extracted_proofs=sum(not x["forallRaw"] for x in cert))
    put(AUDIT/'independent_certification.json',result)
    put(AUDIT/'proof_edges.json',deps)
    print(result)
if __name__=='__main__':
    if '--check' not in sys.argv:invoke()
    check()
