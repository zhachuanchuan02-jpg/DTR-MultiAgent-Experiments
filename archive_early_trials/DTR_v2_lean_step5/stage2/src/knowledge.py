"""Pre-suffix private inventory. Semantic annotations are deliberately separate from outcomes."""
from design import *
from pool import TRIVIAL
from verifier import Worker
from review import drafts,decisions
import csv,sys,subprocess,collections
HOME=ROOT/'lean_env'; KN=D/'semantics.tsv'; CERT=A/'semantic_lean.json'
def eligible(b):return not any(e['verified']for e in b['events'])
def inventory(b):
    return {'L%d%d'%(e['round'],e['seat']):e for e in b['events']if (e['lemma']or{}).get('ok')}
def book():
    with KN.open()as f:return list(csv.DictReader(f,delimiter='\t'))
def peek(ids):
    dec=decisions();known={(x['id'],s)for x in book()for s in x['aliases'].split(',')}
    for id,b in drafts():
        if not eligible(b)or ids and id not in ids:continue
        facts=inventory(b);unseen=[k for k,e in facts.items()if not e['shared']and (id,k)not in known]
        if not ids and not unseen:continue
        q=b['q'];print(id,q['binders'],':',q['goal'])
        for alias,e in facts.items():print(alias,'board'if e['shared']else 'private',e['lemma_goal'])
        for e in b['events']:
            i=e['seat'];r=e['round']
            if r==3 and dec.get((id,i),['K'])[0]=='W':continue
            if e['tip']:print('T%d%d'%(r,i),e['tip'].replace('\n',' ')[:1200])
        if not ids:break
def tactic_tests():
    selected=read(D/'selected.json');data=[];t0=utctime()
    with Worker()as w:
        for id,b in drafts():
            if not eligible(b):continue
            for alias,e in inventory(b).items():
                if e['shared']:continue
                goal=e['lemma_goal'];tests=[]
                for tac in TRIVIAL:
                    res=w.verify(b['q'],tac,{},(alias,goal))
                    err=res.get('error','')
                    assert not err.startswith('safety:')
                    tests.append(dict(tactic=tac,ok=res['ok'],error_sha=sha(err),source_sha=res.get('source_sha'),unclear=bool(re.search(r'heartbeat|timed out|maximum recursion|resource limit',err,re.I))))
                data.append(dict(id=id,alias=alias,goal_sha=sha(goal),tests=tests,hits=[v['tactic']for v in tests if v['ok']],unclear=any(v['unclear']for v in tests)))
    result=dict(start=t0,end=utctime(),selected_sha=fhash(D/'selected.json'),queries=8*len(data),items=data)
    put(A/'private_tactics.json',result,locked=True)
    print('private claims',len(data),'tactic checks',8*len(data),'with easy proofs',sum(bool(x['hits'])for x in data))
def certificates():
    head=['import Mathlib','set_option autoImplicit false','set_option Elab.async false','set_option maxHeartbeats 450000','set_option maxRecDepth 2000','open scoped Real Nat Topology Polynomial BigOperators']
    names=[];parts=head.copy();certs={}
    def add(ns,s):
        assert not re.search(r'\b(?:sorry\w*|admit\w*|axiom|native_decide|trustCompiler|implemented_by|unsafe|run_tac|def|set_option|import|opaque|run_cmd)\b',s)
        z=re.findall(r'(?m)^theorem (\w+)',s)
        assert len(z)==len(set(z))and z
        parts.extend(['namespace '+ns,s]+['#print axioms '+k for k in z]+['end '+ns])
        names.extend([ns+'.'+v for v in z])
    for f in sorted((ROOT/'qa').glob('sem_*.fragment')):
        ns=f.stem[4:];add('Compare'+ns,f.read_text());certs[f.name]=fhash(f)
    if (A/'private_tactics.json').exists():
        qs={j:b for j,b in drafts()}
        for x in read(A/'private_tactics.json')['items']:
            if not x['hits']:continue
            id=x['id'];k=x['alias'];b=qs[id];g=inventory(b)[k]['lemma_goal']
            assert x['goal_sha']==sha(g)
            src='\n'.join('theorem '+t+' '+b['q']['binders']+' : '+g+' := by '+t for t in x['hits'])
            add('Simple'+id+k,src)
    path=HOME/'Stage2Semantics.lean';path.write_text('\n'.join(parts)+'\n')
    t0=utctime()
    cp=subprocess.run([str(HOME/'runlean'),path.name],cwd=HOME,env={'HOME':str(Path.home()),'PATH':'/usr/bin:/bin','LANG':'en_US.UTF-8'},stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=2400)
    result=cp.stdout.decode();log=LOG/'Stage2Semantics.log';log.write_text(result)
    found={k:sorted(set(v.split(', '))-{''})for k,v in re.findall(r"'((?:Compare|Simple)[\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",result)}
    ok=cp.returncode==0 and sorted(found)==sorted(names)and all(set(a)<={'propext','Classical.choice','Quot.sound'}for a in found.values())and 'sorry'not in result
    put(CERT,dict(ok=ok,started=t0,finished=utctime(),tests=len(found),axioms=found,fragments=certs,source_sha=fhash(path),log_sha=sha(result)))
    print('semantic certificates',len(found),'/',len(names),ok)
    if not ok:
        print('\n'.join(v[:180]for v in result.splitlines()if 'error'in v)[:990]);raise SystemExit(1)
def groups():
    sm=read(CERT);assert sm['ok']and sm['source_sha']==fhash(HOME/'Stage2Semantics.lean')and sm['log_sha']==fhash(LOG/'Stage2Semantics.log')
    assert sm['fragments']=={f.name:fhash(f)for f in sorted((ROOT/'qa').glob('sem_*.fragment'))}
    tac=read(A/'private_tactics.json');assert tac['selected_sha']==fhash(D/'selected.json')
    trials={(x['id'],x['alias']):x for x in tac['items']};inventory_rows=[];claims=set()
    for (id,b)in drafts():
        if not eligible(b):continue
        for k,e in inventory(b).items():
            inventory_rows.append(dict(id=id,alias=k,public=int(e['shared']),goal=e['lemma_goal'],proof_sha=e['lemma']['source_sha']))
            if not e['shared']:claims.add((id,k))
    assert set(trials)==claims
    used=set();groups=[]
    for x in book():
        k=x['id'];alias=x['aliases'].split(','); keys={(k,a)for a in alias}
        assert keys<=claims and not used&keys and len(keys)==len(alias)
        used|=keys
        s=x['status'];assert s in ['earlier','private','public','trivial','unresolved','target','offtopic']
        assert len(x['reason'])>=6 and (k,x['group'])not in {(z['id'],z['group'])for z in groups}
        if x['certificates']!='-':
            assert all('Compare'+k+'.'+t in sm['axioms']for t in x['certificates'].split(','))
        members=[trials[z]for z in keys]
        assert all(len(z['tests'])==8 for z in members)
        for z in members:
            assert all('Simple'+k+z['alias']+'.'+v in sm['axioms']for v in z['hits'])
        one_step=any(z['hits']for z in members);amb=any(z['unclear']for z in members)
        groups.append(dict(**x,holders=sorted({int(a[2])for a in alias}),easy=one_step,timeout=amb,
                 board_outside=s in ['earlier','private'],never_public=s=='private',strict=s=='private' and not one_step and not amb))
    assert claims==used,sorted(claims-used)
    return inventory_rows,groups
if __name__=='__main__':
    if sys.argv[1]=='view':peek(sys.argv[2:])
    elif sys.argv[1]=='cert':certificates()
    elif sys.argv[1]=='easy':tactic_tests()
    elif sys.argv[1]=='groups':
        items,g=groups();print('inventory',len(items),'groups',len(g),Counter(x['status']for x in g))
