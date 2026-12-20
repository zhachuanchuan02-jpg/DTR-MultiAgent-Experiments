"""Confirm quick proofs of the private lemmas without access to the problem's hypotheses."""
from common import *
import csv,subprocess
E=ROOT/'lean_env'
def main():
    a=read(ROOT/'analysis/private_tactics.json')
    with (ROOT/'analysis/prefix_facts.csv').open() as f:
        claims={(d['id'],d['alias']):d['goal'] for d in csv.DictReader(f) if d['public']=='0'}
    expected=[];body=['import Mathlib','set_option autoImplicit false','set_option Elab.async false',
       'open scoped Real Nat Topology Polynomial BigOperators','namespace Gate15Simple']
    allowed={'simp','omega','linarith','ring','norm_num','nlinarith','positivity','rfl'}
    for s in a['results']:
        q,k=s['id'],s['alias']
        for t in s['solves']:
            n=f'{q}_{k}_{t}'
            g=claims[q,k]
            assert t in allowed and '\n' not in g and ':=' not in g and re.fullmatch('[A-Za-z0-9_]+',n)
            assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|def|theorem|run_cmd|import|example|by|native_decide|Dtr|opaque)\b',g)
            body.extend([f'theorem {n} : {g} := by {t}',f'#print axioms {n}'])
            expected.append('Gate15Simple.'+n)
    body+=['end Gate15Simple','']
    src=E/'Gate15Simple.lean';src.write_text('\n'.join(body))
    start=utctime()
    proc=subprocess.run([str(E/'runlean'),src.name],cwd=E,env={'HOME':str(Path.home()),'PATH':'/usr/bin:/bin'},
       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1200)
    tx=proc.stdout.decode();(ROOT/'logs/Gate15Simple.log').write_text(tx)
    ax={n:sorted(set(a.split(', '))-{''}) for n,a in re.findall(r"'(Gate15Simple[\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",tx)}
    ok=proc.returncode==0 and 'sorry' not in tx and set(ax)==set(expected) and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in ax.values())
    put(ROOT/'analysis/quick_recheck.json',dict(ok=ok,start=start,end=utctime(),expected=expected,axioms=ax,
        source_sha=fhash(src),log_sha=sha(tx),extra_hypotheses=False))
    print('generic tactic hits rechecked without problem hypotheses',len(ax),'/',len(expected),ok)
    require(ok,'review Gate15Simple.log')
if __name__=='__main__':main()
