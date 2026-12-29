"""Offline curation. Reads two snapshots and only the exclusion manifest."""
from core import *
from inspect_pool import m,d,avail,old,csv,data
from verifier import Worker,seal,declaration,ENV
from certify import check_version
import io,subprocess,difflib
DOM=('alg','num','dis','fun')
choices=[r.get('index',r['name']) for r in
         map(json.loads,(AUDIT/'provenance_private.jsonl').read_text().splitlines())]
tactics='simp ring linarith nlinarith omega norm_num aesop decide positivity tauto'.split()
def question(j,k):
    uid=f'H{j+1:02}'
    if isinstance(k,int):
        x=avail[k]
        raw=x['autoformalization']
        pre,name,t=re.fullmatch(r'\s*import Mathlib\s*((?:open [^\n]+\s+)*)theorem (\S+)\s*(.*?)\s*:=\s*by\s*',raw,re.S).groups()
        extra=pre.strip()
        private=dict(source='FormalMATH',subset=x['source'],index=k,compiler_feedback_bool=x['compiler_feedback_bool'],
                     refined_sha=sha(x['refined_statement']),solution_sha=sha(x['solution']),alias=x['theorem_names'])
        t=' '.join(t.split()).replace('(_ : 2 ≤ a)','(ha : 2 ≤ a)')
    else:
        raw=m[k];t=raw.replace('answer(', '(');extra='';name=k
        private=dict(source='miniF2F',subset='Valid')
    assert name not in {r['src_name'] for r in old}
    depth=0
    for i,c in enumerate(t):
        if c==':' and not depth: break
        depth+=(c in '({[')-(c in ')}]')
    b,g=t[:i].strip(),t[i+1:].strip()
    args=re.findall(r'(?:^|\) |\} )[({]([\w\s\x27]+?) :',b)
    args=' '.join(args).split()
    q=seal(dict(id=uid,domain=DOM[j%4],difficulty='H'+str(1+j//8),opens=extra,binders=b,goal=g))
    return q,args,dict(id=uid,name=name,raw_sha=sha(raw),**private)
def fingerprints():
    blocks={}
    for k in choices:
        if isinstance(k,int):
            text=re.sub(r'\s+','',avail[k]['solution'])
            n=min(64,len(text))
            assert n>=32
            blocks.setdefault(str(n),set()).update(sha(text[i:i+n]) for i in range(0,len(text)-n+1,32))
    put(AUDIT/'reference_hashes.json',{n:sorted(v) for n,v in blocks.items()})
def main():
    assert len(old)==416 and len(d)==5560 and len(set(choices))==24
    require(not (DATA/'config.json').exists(),'host run already started')
    version=check_version()
    fingerprints()
    batch=[question(j,k) for j,k in enumerate(choices)]
    inputs=[];metadata=[];results={};priv=[];near={}
    code='import Mathlib\nset_option autoImplicit false\nopen scoped Real Nat Topology Polynomial BigOperators\n'
    for q,args,p in batch:
        uid=q['id']
        code+='namespace '+uid+'\n'+q['opens']+'\n'+declaration(q)+'\n  sorry\nend '+uid+'\n'
        print(uid,'prepared',flush=True)
        priv.append(p)
    write(ENV/'Headers.lean',code)
    with Worker() as w:
        for q,args,p in batch:
            uid=q['id']
            ref=w.static(q)
            require(ref['ok'],str((uid,ref)))
            q['type_hash']=ref['type_hash']
            assert all(q['type_hash'] not in [r['type_hash'],r['type_alpha']] and q['decl_sha']!=r['decl_sha'] for r in old)
            forms=lambda row:re.sub(r'\s+','',row['binders']+':'+row['goal'])
            near[uid]=sorted([(round(difflib.SequenceMatcher(None,forms(q),forms(r),autojunk=False).ratio(),3),r['id']) for r in old],reverse=True)[:3]
            inputs.append({k:q[k] for k in 'id domain difficulty opens binders goal'.split()})
            metadata.append(dict(id=uid,domain=q['domain'],difficulty=q['difficulty'],args=' '.join(args),decl_sha=q['decl_sha'],type_hash=q['type_hash'],bare_sha256=sha(inputs[-1])))
            results[uid]={}
            for t in tactics:
                res=w.verify(q,t)
                require(not res['ok'] and not res['error'].startswith(('body:', 'safety:', 'statement:', 'bad input','unknown tactic')),str((uid,t,res)))
                results[uid][t]=res
            print(uid,'10 rejected',flush=True)
            put(AUDIT/'tactics.json',results)
    proc=subprocess.run([str(ENV/'runlean'),'Headers.lean'],cwd=ENV,text=True,capture_output=True,timeout=600)
    write(AUDIT/'headers.log',proc.stdout+proc.stderr)
    require(proc.returncode==0 and proc.stdout.count("declaration uses `sorry`")==24,'header compilation')
    assert len(set(q['type_hash'] for q in metadata))==24
    buf=io.StringIO();writer=csv.DictWriter(buf,fieldnames=list(metadata[0]));writer.writeheader();writer.writerows(metadata)
    write(ROOT/'pool/manifest.csv',buf.getvalue())
    write(ROOT/'pool/hard_24.jsonl',''.join(canonical(x)+'\n' for x in inputs))
    write(AUDIT/'provenance_private.jsonl',''.join(canonical(x)+'\n' for x in priv))
    put(AUDIT/'offline.json',dict(version=version,headers=24,failures=240,header_sha=fhash(ENV/'Headers.lean'),
          excluded=len(old),nearest=near,excluded_manifest_sha=fhash(ROOT.parent/'pool/manifest.csv'),
          sources={x:fhash(data/x) for x in ('Valid.lean','FormalMATH_all.json')},
          hashes={x:fhash(ROOT/x) for x in ['pool/manifest.csv','pool/hard_24.jsonl','audit/tactics.json','audit/provenance_private.jsonl','audit/headers.log','audit/reference_hashes.json']}))
if __name__=='__main__':main()
