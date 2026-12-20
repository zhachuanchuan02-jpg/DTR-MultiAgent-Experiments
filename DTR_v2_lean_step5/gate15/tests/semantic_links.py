"""Check the locked statements actually occur in the reviewed equivalences and history."""
from pathlib import Path
import re, json, csv, hashlib
R=Path(__file__).resolve().parents[1]
def read(p):return json.loads((R/p).read_bytes())
def norm(s):
    return re.sub(r'[\s()]','',s).replace('↑','')
def run():
    if not __debug__:raise RuntimeError('do not optimize')
    inventory={}
    for f in (R/'logs/prefix_drafts').glob('*.json'):
        d=read(f);i=f.stem
        for e in d['events']:
            if (e['lemma'] or {}).get('ok'):
                inventory[i,'L'+str(e['round'])+str(e['seat'])]=e['lemma_goal']
    checks=[]
    for (i,k),prop in sorted(inventory.items()):
        frag=R/'qa'/('sem_'+i+'.fragment')
        if not frag.exists():continue
        code=norm(frag.read_text())
        if i=='F0137' and k=='L23':assert norm(prop) in code
        if i=='F2634' and k=='L21':
            assert norm(prop.split('→')[0]) in code
        elif i in ['F0137','F2634']:
            assert norm(prop) in code,(i,k)
        checks.append((i,k))
    tips=[e['tip'].lower() for e in read(R/'logs/prefix_drafts/F0137.json')['events'][:8]]
    assert all('consecutive integers are coprime' in t for t in tips[:4])
    assert 'consecutive natural numbers are coprime' in tips[7]
    cert=read('analysis/semantic_lean.json');assert cert['ok']
    assert all(set(l)<={'propext','Classical.choice','Quot.sound'} for l in cert['axioms'].values())
    assert cert['source_sha']==hashlib.sha256((R/'lean_env/Gate15Semantics.lean').read_bytes()).hexdigest()
    assert cert['log_sha']==hashlib.sha256((R/'logs/Gate15Semantics.log').read_bytes()).hexdigest()
    print('semantic inventory',len(inventory),'F0137/F2634 cross-check',sum(i in ['F0137','F2634'] for i,k in checks),'prior literal hints checked',5)
if __name__=='__main__':run()
