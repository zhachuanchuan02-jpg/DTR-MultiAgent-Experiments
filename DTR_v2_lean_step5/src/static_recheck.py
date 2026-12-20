"""Independent plain-CLI check. No K/V state, response cache or provider SDK."""
from common import *
import subprocess
from pool import TRIVIAL
from verifier import ENV,check_target
def compile_static(pressure=False):
    qs=(read(ROOT/'data/pressure_rule.json')['anchors'] if pressure else
        read(ROOT/'data/calibration.json')+read(ROOT/'data/held_out.json'))
    label='pressure_static' if pressure else 'static_second'
    opts='import Mathlib\nset_option autoImplicit false\nset_option Elab.async false\nset_option linter.unusedVariables false\nset_option maxHeartbeats 450000\nset_option maxRecDepth 2000\nopen scoped Real Nat Topology Polynomial BigOperators\n'
    s=[opts]
    for q in qs:
        check_target(q)
        b,g,n=q['binders'],q['goal'],'PoolProp_'+q['id']
        s.extend([f'def {n} {b} : Prop := ({g})',f'#print axioms {n}',f'example {b} : True := by'])
        for tactic in TRIVIAL:
            s.append('  fail_if_success\n    have dtrCheck : ('+g+') := by '+tactic)
        s.append('  trivial\n')
    path=ENV/('PressureStatic.lean' if pressure else 'PoolStatic.lean');path.write_text('\n'.join(s)+'\n')
    start=utctime()
    proc=subprocess.run([str(ENV/'runlean'),path.name],cwd=ENV,env={'HOME':str(Path.home()),'PATH':'/bin:/usr/bin','LANG':'en_US.UTF-8'},stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900)
    res=proc.stdout.decode()
    (ROOT/'logs'/(label+'.log')).write_text(res)
    axmap={k:(v or '') for k,v in re.findall(r"'PoolProp_(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",res)}
    check=dict(start=start,end=utctime(),returncode=proc.returncode,questions=len(qs),static=len(axmap),checks_per_problem=TRIVIAL,
               source_sha=fhash(path),log_sha=sha(res),error_lines=sum('error' in x for x in res.splitlines()),
               unexpected_axioms={k:v for k,v in axmap.items() if set(v.split(', '))-{'','propext','Quot.sound','Classical.choice'}})
    print(check)
    put(ROOT/'analysis'/(label+'.json'),check)
    require(proc.returncode==0 and len(axmap)==len(qs) and not check['unexpected_axioms'],'declaration or triviality failure')
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--pressure',action='store_true')
    compile_static(parser.parse_args().pressure)
