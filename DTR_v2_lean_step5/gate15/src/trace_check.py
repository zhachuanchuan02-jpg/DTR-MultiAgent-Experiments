"""Recompute named dependencies independently from a new CLI environment."""
from clean_audit import *
import csv
def main():
    names=['import Mathlib','set_option autoImplicit false','set_option Elab.async false',
        'set_option linter.unusedVariables false','set_option maxHeartbeats 450000',
        'set_option maxRecDepth 2000','open scoped Real Nat Topology Polynomial BigOperators',
        (ROOT/'qa/dependency_header.leanpart').read_text()]
    refs={};hashes={}
    for event,kind,items,q,out in gather():
        if len(items)==1:continue
        context='Trace'+event
        names.append('namespace '+context)
        for a in items:
            require(a['binders']==q['binders'],'changed binder')
            require(not re.search(r'\b(?:sorry|sorryAx|admit|native_decide|set_option|run_tac|unsafe|trustCompiler|axiom|import|def|theorem|example|run_cmd|auditDirect|namespace|section)\b',a['body']+' '+a['goal'],re.I),'untrusted')
            names.append('theorem '+a['name']+' '+q['binders']+' : '+a['goal']+' := by\n'+a['body'])
        labels=','.join('"'+context+'.'+a['name']+'".toName' for a in items[:-1])
        owner=context+'.'+items[-1]['name']
        names+=['#print axioms '+items[-1]['name'],'end '+context,
                'open Lean Elab Command in','run_cmd do',
                '  let used := auditDirect (← getEnv) "'+owner+'".toName #['+labels+']',
                '  logInfo ("CHECKED/'+event+'/:" ++ String.intercalate "," (used.toList.map toString))']
        refs[event]=sorted(context+'.DtrLemma'+a[1:] for a in out['semantic'])
        hashes[event]=out['source_sha']
    file=ENV/'Gate15Trace.lean';file.write_text('\n'.join(names)+'\n')
    start=utctime()
    p=subprocess.run([str(ENV/'runlean'),file.name],cwd=ENV,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
      env={'PATH':'/usr/bin:/bin','HOME':str(Path.home()),'LANG':'en_US.UTF-8'},timeout=2200)
    raw=p.stdout.decode();(ROOT/'logs/Gate15Trace.log').write_text(raw)
    independent={tag:sorted(k.split(',')) if k else [] for tag,k in re.findall(r'CHECKED/(\w+)/:([A-Za-z0-9_,.]*)',raw)}
    diff=[k for k,v in refs.items() if independent.get(k)!=v]
    ok=not diff and p.returncode==0 and 'sorry' not in raw and 'AuditOverflow' not in raw and set(independent)==set(refs)
    report=dict(ok=ok,expected=len(refs),observed=len(independent),direct_links=sum(map(len,independent.values())),utc_start=start,utc_end=utctime(),mismatch=diff,independent=independent,body_sha=hashes,lean_sha=fhash(file),log_sha=sha(raw))
    put(ROOT/'analysis/trace_audit.json',report)
    print('Trace test',ok,len(independent),'/',len(refs),'differences',len(diff))
    if not ok:
        print('\n'.join(x[:120] for x in raw.splitlines() if 'error' in x)[:460]);raise SystemExit(1)
if __name__=='__main__':main()
