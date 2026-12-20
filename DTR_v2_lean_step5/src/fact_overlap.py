"""Lean checks of redundant private claims in the three frozen pilot states.
Equivalences are asserted without the original problem hypotheses.
"""
from common import *
from subprocess import run,PIPE,STDOUT
def check():
    alias=[];total=0;record=[]
    source=['import Mathlib','set_option autoImplicit false','set_option Elab.async false','namespace PilotOverlap',
            '-- Only calibration diagnostics. Original problem hypotheses are deliberately unavailable.']
    for q in read(ROOT/'data/inspection.json'):
        snap=read(ROOT/'data/snapshots'/(q+'.json'));b=snap['body']
        require(snap['sha']==sha(b),'snapshot changed')
        public={k:v['goal'] for c in b['c0'] for k,v in c['facts'].items()}
        private={k:v['goal'] for s in b['priv'] for k,v in s['own'].items() if k not in public}
        same=0
        for k,g in private.items():
            match=next((key for key,v in public.items() if v==g),None)
            if match is not None:proof='Iff.rfl';mode='identical';same+=1
            else:
                require(q=='F3647' and k=='L33' and g=='f 0 * (f 0 - 1) = 0' and public['L24']=='f 0 * f 0 = f 0','requires review')
                match='L24';proof='by\n  constructor <;> intro u <;> linarith';mode='algebraic'
            bind='(f : ℝ → ℝ)' if q=='F3647' else ''
            n=q+'_'+k+'_'+match
            source.extend(['theorem '+n+' '+bind+' : ('+g+') ↔ ('+public[match]+') := '+proof,'#print axioms '+n])
            record.append(dict(q=q,private=k,public=match,type=mode,name=n,priv_goal=g,pub_goal=public[match]))
        alias.append(dict(id=q,n_private=len(private),n_public=len(public),exact=same,bound_sha=snap['sha']))
        total+=len(private)
    require(total==len(record)==6,'unexpected inventory')
    source+=['end PilotOverlap']
    folder=ROOT/'lean_env';p=folder/'Gate1Overlap.lean';p.write_text('\n'.join(source)+'\n')
    require(not re.search(r'\b(?:sorry|admit|native_decide|axiom|unsafe|trustCompiler)\b',p.read_text()),'invalid source')
    cp=run([str(folder/'runlean'),p.name],cwd=folder,env={'HOME':str(Path.home()),'PATH':'/usr/bin:/bin','LANG':'en_US.UTF-8'},timeout=900,stdout=PIPE,stderr=STDOUT)
    log=cp.stdout.decode();(ROOT/'logs/Gate1Overlap.log').write_text(log)
    checks={k:sorted(set(v.split(', '))-{''}) for k,v in re.findall(r"'PilotOverlap\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)}
    ok=cp.returncode==0 and set(checks)=={a['name'] for a in record} and all(set(d)<={'Classical.choice','Quot.sound','propext'} for d in checks.values()) and 'sorry' not in log
    out=dict(scope='pilot, not solver outputs',verified=ok,n=total,exact=sum(r['exact'] for r in alias),per_snapshot=alias,links=record,axioms=checks,
        lean_sha=fhash(p),log_sha=sha(log))
    put(ROOT/'analysis/overlap.json',out)
    print('checked',len(checks),'exact',out['exact'],'local equivalence',ok)
    require(ok,'overlap control')
if __name__=='__main__':check()
