"""Standalone compiler and offline dependency checks. The solver module is never imported."""
from rawcodec import *
from common import *
import subprocess,collections,time
ENV=ROOT/'audit_env';AX={'propext','Classical.choice','Quot.sound'}
HEAD=['import Mathlib','set_option autoImplicit false','set_option Elab.async false','set_option linter.unusedVariables false',
      'set_option maxHeartbeats 450000','set_option maxRecDepth 2000','open scoped Real Nat Topology Polynomial BigOperators']
def emit(q,event,items,result):
    space='S2Run_'+event
    buffer=['namespace '+space];parts=[]
    assert len(items)==len(result['proofs'])
    for a,proof in zip(items,result['proofs']):
        assert re.fullmatch(r'Dtr(Goal|Lemma[1-6][1-4])',a['name'])and a['binders']==q['binders']
        assert a['name']==proof['name']and set(proof['axioms'])<=AX
        cmd='theorem '+a['name']+' '+q['binders']+' : '+a['goal']+' := by\n'+a['body']
        buffer.append(cmd);parts+=[cmd,'#print axioms '+a['name']]
    assert sha('\n'.join(HEAD[:2]+HEAD[4:]+parts)+'\n')==result['source_sha']
    t=items[-1];n=t['name'];owner=space+'.'+n
    aliases=','.join('"'+space+'.'+v['name']+'".toName'for v in items[:-1])
    buffer+=['example '+q['binders']+' : ('+t['goal']+') := @'+n+' '+' '.join(q['args']),
             '#print axioms '+n,'end '+space,'open Lean Elab Command in','run_cmd do',
             '  let env ← getEnv','  let name := "'+owner+'".toName',
             '  let some (.thmInfo info) := env.find? name | throwError "not a theorem"',
             '  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"',
             '  let used := auditDirect env name #['+aliases+']',
             '  logInfo ("S2PASS/'+event+'/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))']
    spec=dict(event=event,owner=owner,decl_sha=q['decl_sha'],goal_sha=sha(t['goal']),source_sha=result['source_sha'],expected_type=result['proofs'][-1]['type_hash'],
          expected_axioms=sorted(result['proofs'][-1]['axioms']),expected_deps=sorted(result['semantic']),proofs=len(items))
    return buffer,spec
def compile_cli(name,jobs):
    assert __debug__ and re.fullmatch(r'[A-Za-z0-9]+',name)
    t=utctime();src=HEAD+[(ROOT/'qa/dependency_header.leanpart').read_text()]
    entries=[]
    for q,arm,run in jobs:
        for key,items,result in unpack(q,arm,run):
            body,spec=emit(q,key,items,result)
            src+=body;entries.append(spec)
    assert len({x['event']for x in entries})==len(entries)
    lean=ENV/(name+'.lean');lean.write_text('\n'.join(src)+'\n')
    assert not re.search(r'\b(sorry\w*|admit\w*|axiom|native_decide|unsafe|run_tac|trustCompiler)\b',lean.read_text(),re.I)
    cp=subprocess.run([str(ENV/'runlean'),lean.name],cwd=ENV,env={'HOME':str(Path.home()),'PATH':'/usr/bin:/bin','LANG':'en_US.UTF-8'},
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=4500)
    log=ROOT/'logs'/(name+'.log');log.write_bytes(cp.stdout);out=cp.stdout.decode()
    ax={owner:sorted(set(v.split(', '))-{''}) for owner,v in re.findall(r"'(S2Run_[\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",out)}
    check={e:(ty,deps)for e,ty,deps in re.findall(r'S2PASS/(\w+)/(\d+)/([A-Za-z0-9_,.]*)',out)}
    for r in entries:
        ty,deps=check.get(r['event'],(None,''))
        links=sorted('L'+x.split('DtrLemma')[-1]for x in deps.split(',') if x)
        r.update(rechecked_type=ty,semantic=links,axioms=ax.get(r['owner']))
        r['match']=(r['axioms']==r['expected_axioms'] and ty==r['expected_type'] and links==r['expected_deps'] and set(r['axioms'])<=AX)
    info=dict(tag=name,utc_start=t,utc_end=utctime(),lean_returncode=cp.returncode,counts=dict(collections.Counter(k['event'].split('_')[-1]for k in entries)),
          expected=len(entries),verified=sum(k['match']for k in entries),reconstructed_declarations=len(entries),
          errors=sum(': error' in line for line in out.splitlines()),illegal_axioms=sorted(set().union(*ax.values())-AX),
          sorry=len(re.findall(r'\bsorry(?:Ax)?\b',out)),admit=len(re.findall(r'\badmit\b',out)),source_sha=fhash(lean),log_sha=fhash(log))
    info['ok']=info['verified']==len(ax)==len(check)==len(entries) and cp.returncode==0 and not any(info[k]for k in ('errors','sorry','admit','illegal_axioms'))and 'AuditOverflow'not in out
    dest=ROOT/'checks'/(name+'.json');put(dest,dict(**info,items=entries))
    print('CLI',name,info['ok'],info['verified'],'of',len(entries),'errors',info['errors'],flush=True)
    require(info['ok'],'CLI independent verification mismatch: '+name)
    return info,entries
def recheck(name,cases,shard=160):
    qmap={q['id']:q for q in read(ROOT/'data/pool.json')};start=utctime();items=[];batches=[]
    for i in range(0,len(cases),shard):
        jobs=[(qmap[q],a,read(ROOT/'logs/runs'/q/(a+'.json'))) for q,a in cases[i:i+shard]]
        b,items0=compile_cli(name+f'Part{1+i//shard:02d}',jobs);batches.append(b);items.extend(items0)
    assert len(items)==len({x['event']for x in items})and all(x['match'] for x in items)
    return dict(utc_start=start,utc_end=utctime(),tag=name,ok=True,independent_dir='audit_env',sessions=len(batches),runs=len(cases),expected=len(items),verified=len(items),
        counts=dict(collections.Counter(x['event'].split('_')[-1]for x in items)),hash_matched=len(items),type_matched=len(items),sorry=0,admit=0,illegal_axioms=[],
        direct_dependencies=sum(len(x['semantic'])for x in items),batches=batches,items=items)
