"""Additional human/Codex source-quality checks. No imports from the model dispatcher."""
from common import *
import subprocess
E=ROOT/'lean_env'
def run():
    qs=read(ROOT/'data/calibration.json')
    opts='import Mathlib\nset_option autoImplicit false\nset_option Elab.async false\nset_option linter.unusedVariables false\nset_option maxHeartbeats 450000\nset_option maxRecDepth 2000\nopen scoped Real Nat Topology Polynomial BigOperators\n'
    items=[opts]
    for q in qs:
        b=(ROOT/'qa'/(q['id']+'.leanpart')).read_text()
        require(not re.search(r'\b(?:sorry|admit|axiom|native_decide|trustCompiler|unsafe|def|theorem|example|run_tac)\b',b),'proof')
        stmt=f"theorem DtrGoal {q['binders']} : {q['goal']} := by"
        require(sha(stmt)==q['decl_sha'],'wrong binder')
        name="Control"+q['id']
        items+=[f'namespace {name}',stmt,b,'#print axioms DtrGoal',f'end {name}']
    f=E/'SourceWitness.lean'
    f.write_text('\n'.join(items)+'\n')
    t=utctime()
    proc=subprocess.run([str(E/'runlean'),f.name],timeout=1200,cwd=E,env={'HOME':str(Path.home()),'PATH':'/usr/bin:/bin'},stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    output=proc.stdout.decode()
    (ROOT/'logs/SourceWitness.log').write_text(output)
    obs={n:set(a.split(', '))-{''} for n,a in re.findall(r"'Control(\w+)\.DtrGoal' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",output)}
    ok=proc.returncode==0 and len(obs)==len(qs) and all(x<={'propext','Classical.choice','Quot.sound'} for x in obs.values()) and 'sorry' not in output
    info=dict(purpose='source quality only',model_outcome=False,ok=ok,utc_start=t,utc_end=utctime(),source_sha=fhash(f),log_sha=sha(output),ids=[q['id'] for q in qs],axioms={n:sorted(v) for n,v in obs.items()})
    put(ROOT/'analysis/source_witness.json',info)
    print('additional local source proof',ok,len(obs))
    if not ok:
        print('\n'.join(a[:110] for a in output.splitlines() if 'error' in a)[:1400])
        raise SystemExit(1)
if __name__=='__main__':run()
