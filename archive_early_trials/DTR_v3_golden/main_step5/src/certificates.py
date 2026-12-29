"""Layer 3A. Fresh Lean, clean Mathlib per proof, separate exact theorem and independent kernel specification."""
from common import *
import subprocess,concurrent.futures
AX={'propext','Classical.choice','Quot.sound'}
def fixtures():
    return [dict(tag='f.ok',scope='',spec='∀ (n : ℕ), n = n',code='theorem DtrGoal (n : ℕ) : n = n := by\n  rfl\n',names=['DtrGoal']),
           dict(tag='f.bad',scope='',spec='False',code='theorem DtrGoal : False := by\n  sorry\n',names=['DtrGoal']),
           dict(tag='f.other',scope='',spec='False',code='theorem DtrGoal : True := by\n  trivial\n',names=['DtrGoal']),
           dict(tag='f.foreign',scope='',spec='True',code='axiom alien : True\ntheorem DtrGoal : True := alien\n',names=['DtrGoal']),
           dict(tag='f.leak',scope='',spec='True',code='theorem DtrGoal : True := alien\n',names=['DtrGoal'])]
def with_header(t,qs):
    c=t.copy()
    if c['tag'].startswith('f.'):b='(n : ℕ)' if c['tag']=='f.ok' else ''
    else:b=qs[c['tag'].split('.')[0]]['binders']
    pre='∀ '+b+', ' if b else ''
    require(c['spec'].startswith(pre),'spec binder mismatch')
    goal=c['spec'][len(pre):]
    c['header']='theorem DtrAuditHeader '+b+' : ('+goal+') ↔ ('+goal+') := Iff.rfl\n'
    return c
def process(index,tasks,qs,location):
    w=location/f'shard_{index:03d}';w.mkdir(parents=True,exist_ok=True)
    inp=w/'input.jsonl';out=w/'output.jsonl';err=w/'stderr.log'
    cases=[with_header(x,qs) for x in fixtures()+[x['case'] for x in tasks]]
    input_text=''.join(canonical(x)+'\n' for x in cases)
    env=dict(PATH='/usr/bin:/bin',HOME=str(ROOT/'lean_env/home'),TMPDIR=str(ROOT/'lean_env/tmp'),LANG='en_US.UTF-8')
    lean=ROOT/'lean_env/runlean';cert=ROOT/'lean_env/CertifyNamed.lean';meta=w/'process.json'
    if not meta.exists():
        inp.write_text(input_text);start=utctime()
        with inp.open('rb') as i,out.open('wb') as o,err.open('wb') as e:
            proc=subprocess.Popen([lean,'--run','CertifyNamed.lean'],stdin=i,stdout=o,stderr=e,cwd=lean.parent,env=env)
            rc=proc.wait(timeout=14000)
        require(rc==0,'clean worker failed')
        put(meta,dict(number=index,pid=proc.pid,begin=start,end=utctime(),n=len(tasks),code=fhash(cert),input=fhash(inp),output=fhash(out)),locked=True)
    z=read(meta)
    require(z['code']==fhash(cert) and z['input']==fhash(inp)==sha(input_text) and z['output']==fhash(out),'clean shard changed')
    reports=rows(out)
    require([v['ok'] for v in reports[:5]]==[True,False,False,False,False] and len(reports)==5+len(tasks),'fixture or count')
    records=[];mismatches=[]
    for src,r in zip(tasks,reports[5:]):
        tag=src['case']['tag']
        require(tag==r['tag'],'case order')
        if not r['ok']:
            mismatches.append(dict(tag=tag,reason=r['reason'][:350]));continue
        require(r['literalHeader'] and r['forallKernel'],'type equivalence')
        require(len(r['reports'])==len(src['expected']),'dependency missing')
        for a,b in zip(r['reports'],src['expected']):
            require(a['name']==b['name'] and a['type_hash']==b['type_hash'] and set(a['axioms'])==set(b['axioms'])<=AX and a['deps']==b['deps'],'certificate mismatch '+tag)
        leaf=r['reports'][-1]
        records.append(dict(tag=tag,decl_sha=src['decl_sha'],target_sha=src['target_sha'],type_hash=leaf['type_hash'],
                 source_sha=src['source_sha'],axioms=leaf['axioms'],deps=leaf['deps'],shard=index,forallRaw=r['forallRaw']))
    if mismatches:put(w/'disagreements.json',mismatches)
    signal('independent kernel shard',index,'accepted',len(records),'unresolved',len(mismatches))
    return records
def batches(tasks):
    groups=[]
    for use_repeat in (False,True):
        cohort=[z for z in tasks if z['case']['tag'].split('.')[1].startswith('rep_')==use_repeat]
        if not cohort:continue
        n=max(2,math.ceil(len(cohort)/1800));n+=n%2
        groups.extend(cohort[k::n] for k in range(n))
    return groups
def run():
    require((ROOT/'DISPATCH_STOPPED').exists(),'inference active')
    qs=read(DATA/'plan.json')['body']['questions']
    tasks=rows(AUDIT/'clean_jobs.jsonl');expected=read(AUDIT/'replay.json')['positive_candidates']
    require(len(tasks)==expected and len(set(x['case']['tag'] for x in tasks))==expected,'claim coverage')
    annex=[]
    for job in tasks:
        z=job.get('inline')
        if not z:continue
        c=job['case'];require(z['tag']==c['tag']+'-inline','mismatched auxiliary tag')
        annex.append(dict(case=dict(tag=z['tag'],scope=c['scope'],spec=c['spec'],code=z['code'],names=['DtrGoal']),
            expected=[z['expected']],decl_sha=job['decl_sha'],target_sha=job['target_sha'],source_sha=z['source_sha']))
    require(len(annex)>=2,'known matched proofs missing')
    root=AUDIT/'kernel';root.mkdir(exist_ok=True)
    version=subprocess.check_output([ROOT/'lean_env/runlean','--version'],env={'PATH':'/bin:/usr/bin'},text=True).strip()
    require('4.33.1' in version,'release drift')
    if (AUDIT/'primary_scope.json').exists():
        prior=read(AUDIT/'primary_scope.json');initial=[j for j in tasks if not j['case']['tag'].split('.')[1].startswith('rep_')]
        require(prior['primary_digest']==sha(initial) and prior['source']==fhash(ROOT/'lean_env/CertifyNamed.lean') and prior['plan']==fhash(DATA/'plan.json'),'prior partition drift')
    batch=batches(tasks);n=len(batch)
    require(sum(map(len,batch))==expected,'lost independent checks')
    signal('fresh verification starting',expected,n)
    with concurrent.futures.ThreadPoolExecutor(2) as ex:
        jobs=[ex.submit(process,k,batch[k],qs,root) for k in range(n)]
        output=[x for j in jobs for x in j.result()]
    require(len(output)==expected,'unresolved clean checks')
    extra=process(n,annex,qs,root)
    require(len(extra)==len(annex),'failed inline certificates')
    canon={t['tag'].removesuffix('-inline'):t for t in extra}
    require(len(canon)==len(extra),'duplicate inline validations')
    put(AUDIT/'declaration_checks.json',canon)
    output.sort(key=lambda x:x['tag'])
    by=Counter();ax=Counter()
    with (AUDIT/'certified.jsonl').open('w') as f:
        for x in output:
            p,a,ri,kind=x['tag'].split('.')
            by[phase(a)+'_'+kind]+=1;by[kind]+=1;ax.update(x['axioms'])
            if kind=='full':
                require(x['target_sha']==x['decl_sha']==qs[p]['decl_sha'],'original goal hash')
                locked=canon.get(x['tag'],x)
                require(locked['target_sha']==locked['decl_sha']==x['decl_sha'] and locked['type_hash']==qs[p]['type_hash'],'original declaration type')
                x['clean_type_hash']=locked['type_hash'];x['contextual_match']=x['type_hash']==x['clean_type_hash']
                require(x['contextual_match']==(x['tag'] not in canon),'context evidence mismatch')
            f.write(canonical(x)+'\n')
    result=dict(lean=version,claims=expected,accepted=len(output),shards=n+1,contextual_rechecks=len(extra),context_hash_disagreements=len(extra),clean_type_disagreements=0,counts=dict(by),axioms=dict(ax),placeholders=0,sorry=0,admit=0,nonstandard_axioms=0,
        declaration_hash_matches=expected,strict_type_matches=expected,kernel_equivalent=expected,dependencies_checked=expected,negative_controls=4*(n+1),
        aux_proof_extraction=sum(not x['forallRaw'] for x in output),source=fhash(ROOT/'lean_env/CertifyNamed.lean'),certified_sha=fhash(AUDIT/'certified.jsonl'))
    put(AUDIT/'kernel.json',result)
    signal('kernel PASS',result)
if __name__=='__main__':run()
