"""Independent kernel pass. Reconstruct jobs from parsed responses, never trust stored Lean code."""
from verifier import *
def check_version():
    v=subprocess.check_output([str(ENV/'runlean'),'--version'],text=True,timeout=30)
    require(v.startswith('Lean (version 4.33.1,'),'Lean version')
    return v.strip()
def case(tag,q,items):
    it=items[-1];g='('+it['goal']+')';b=q['binders']
    require(all(x['binders']==b for x in items),'binder change')
    check_target(q)
    return dict(tag=tag,scope='open scoped Real Nat Topology Polynomial BigOperators\n'+q['opens']+'\n',
        spec=('∀ '+b+', ' if b else '')+g,
        header='theorem DtrAuditHeader '+b+' : '+g+' ↔ '+g+' := Iff.rfl\n',
        code=''.join("theorem {name} {binders} : {goal} := by\n{body}\n".format(**x) for x in items),
        names=[x['name'] for x in items])
def certify(cases):
    if not cases:return []
    p=subprocess.run([str(ENV/'runlean'),'--run','Certify.lean'],cwd=ENV,
        capture_output=True,input=''.join(canonical(c)+'\n' for c in cases),encoding='utf-8',
        timeout=600+150*len(cases))
    require(p.returncode==0,'certifier process failed '+p.stderr[:500]+p.stdout[:300])
    rows=[json.loads(line) for line in p.stdout.splitlines() if line.startswith('{')]
    require([r['tag'] for r in rows]==[c['tag'] for c in cases],'certifier missing result')
    return rows
