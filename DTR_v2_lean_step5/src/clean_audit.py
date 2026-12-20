"""Second channel. Run a *new* plain Lean process on independent namespaces.
Reconstruct proof closure from the accepted events; no use of Worker.lean APIs.
"""
import re,sys,subprocess,collections,os
from common import *
ENV=ROOT/'lean_env'
AX={'propext','Classical.choice','Quot.sound'}
def gather():
    from pressure import activated
    pilot={q['id']:q for q in read(ROOT/'data/calibration.json')+activated()}
    main=sorted((ROOT/'logs/runs').glob('*/*.json'))
    probes=sorted((ROOT/'logs/cap_judgments').glob('*/*.json'))
    for path in main+probes:
        a=read(path);q=pilot[a['id']]
        count=4 if path in probes else 12
        require(len(a['events'])==count and a['decl_sha']==q['decl_sha'],'incomplete or foreign run')
        for e in a['events']:
            for kind in ('lemma','full'):
                outcome=e[kind]
                if not outcome or not outcome['ok']:continue
                name='DtrGoal' if kind=='full' else f"DtrLemma{e['round']}{e['seat']}"
                items=outcome['items']
                t=items[-1]
                require(all(u['binders']==q['binders'] for u in items),'different local context')
                require(t['name']==name and t['goal']==(q['goal'] if kind=='full' else e['lemma_goal']),'target changed')
                require(sha('theorem DtrGoal '+q['binders']+' : '+q['goal']+' := by')==outcome['decl_sha']==q['decl_sha'],'hash mismatch')
                key=f"{q['id']}_{a['arm']}_{e['round']}_{e['seat']}_{kind}"
                yield (key,kind,items,q,outcome)
def recheck(tag):
    require(re.fullmatch(r'Gate1[A-Za-z0-9]+',tag),'audit filename')
    start=utctime()
    parts=['import Mathlib','set_option autoImplicit false','set_option Elab.async false',
           'set_option linter.unusedVariables false','set_option maxHeartbeats 450000','set_option maxRecDepth 2000',
           'open scoped Real Nat Topology Polynomial BigOperators']
    proof_index=[];counts=collections.Counter()
    for key,kind,items,q,out in gather():
        if tag=='Gate1Prefix' and '_prefix_' not in key:
            continue
        space='G1_'+key
        parts.append('namespace '+space)
        for item in items:
            require(re.fullmatch(r'Dtr(Lemma[1-6][1-4]|Goal)',item['name']),'bad name')
            require(not re.search(r"\b(sorry\w*|admit\w*|axiom\w*|run_tac|unsafe|native_decide|set_option|import|theorem|def|example|namespace|end|G1_\w*|trustCompiler|eval|elab)\b|#eval",item['body']+' '+item['goal'],re.I),'rejected source')
            parts.append('theorem '+item['name']+' '+q['binders']+' : '+item['goal']+' := by\n'+item['body'])
        n=items[-1]['name']
        parts.append('example '+q['binders']+' : ('+items[-1]['goal']+') := @'+n+' '+' '.join(q['args']))
        parts.append('#print axioms '+n)
        parts.append('end '+space)
        counts[kind]+=1
        proof_index.append(dict(event=key,name=space+'.'+n,goal_sha=q['decl_sha'],source_sha=out['source_sha'],expected_axioms=out['proofs'][-1]['axioms']))
    require(len(proof_index)>0,'no accepted results to audit')
    body='\n'.join(parts)+'\n'
    file=ENV/(tag+'.lean');file.write_text(body)
    cp=subprocess.run([str(ENV/'runlean'),file.name],cwd=ENV,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env={'PATH':'/usr/bin:/bin','HOME':str(Path.home()),'LANG':'en_US.UTF-8'},timeout=2700)
    s=cp.stdout.decode()
    (ROOT/'logs'/(tag+'.log')).write_text(s)
    observed={n:set(a.split(', '))-{''} for n,a in re.findall(r"'(G1_[\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",s)}
    for d in proof_index:
        d['rechecked_axioms']=sorted(observed[d['name']]) if d['name'] in observed else None
        d['match']=d['name'] in observed and observed[d['name']]==set(d['expected_axioms']) and observed[d['name']]<=AX
    info=dict(start=start,end=utctime(),returncode=cp.returncode,counts=dict(counts),hash_matched=len(proof_index),
              expected=len(proof_index),verified=sum(x['match'] for x in proof_index),source_sha=sha(body),log_sha=sha(s),
              errors=sum('error' in ln for ln in s.splitlines()),sorry=bool(re.search(r'\b(?:sorry|sorryAx|admit)\b',s+'\n'+body)),
              illegal_axioms=sorted(set().union(*observed.values())-AX))
    info['ok']=info['verified']==len(observed)==info['expected'] and cp.returncode==0 and not (info['errors'] or info['sorry'] or info['illegal_axioms'])
    print(info,flush=True)
    put(ROOT/'analysis'/(tag+'.json'),dict(**info,items=proof_index))
    require(info['ok'],'audit needs review')
if __name__=='__main__':recheck(sys.argv[1] if len(sys.argv)>1 else 'Gate1Audit')
