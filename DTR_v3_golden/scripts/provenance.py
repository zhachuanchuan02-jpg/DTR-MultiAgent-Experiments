"""Check source names, exact archival bytes and the permitted statement transformations."""
from inventory import *
from candidates import check_open
import subprocess
VALID='https://github.com/google-deepmind/miniF2F/blob/f0a20e14c1eeccd859d51bb4c2b3ee487889c303/MiniF2F/Valid.lean'
FORMAL='https://huggingface.co/datasets/SphereLab/FormalMATH-All/tree/8eea2550f174ce8b95444334da18a7473c2d169c'
MATHLIB='0df444a360eaa60ab8c11dca51a86af692955474'
def inputs():
 assert file_sha(V2/'data/FormalMATH_all.json')==FORM
 assert file_sha(V2/'data/Valid.lean')==MINI
 return json.load(open(V2/'data/FormalMATH_all.json')), {m[0]:m for m in mini(V2/'data/Valid.lean')}
def trace(q,raw):
 fs,ms=raw;j=q['id'];ops=[];before=''
 if j in ms:
  _,name,text,s,src,sub,opens=ms[j]
  assert src==q['source'] and sub==q['subset']
  where='Valid.lean#'+name
  url=VALID
  if 'answer(' in text:ops.append('answer → parentheses')
  if j in ('M040','M099'):
   old,ins=(('letI P : ℕ → Prop := (Nat.Prime) P (a + b + ((a - b : ℕ) + (a + b)))','Nat.Prime (a + b + ((a - b : ℕ) + (a + b)))')
       if j=='M040' else ('let a := (2 / Real.sqrt 3); u 0 = a ∨ u 0 = -a','u 0 = (2 / Real.sqrt 3) ∨ u 0 = -(2 / Real.sqrt 3)'))
   before=s
   s=' '.join(s.split())
   assert s.endswith(old)
   s=s[:-len(old)]+ins
   ops.append('inline local definition, checked by Iff.rfl')
 else:
  assert re.fullmatch('F[0-9]{4}',j) and q['source']=='FormalMATH-All'
  i=int(j[1:]);obj=fs[i]
  text=obj['autoformalization']
  m=re.fullmatch(r'\s*(?:import Mathlib(?:\.[\w.]+)?\s+)+((?:(?:open (?:scoped )?[\w. ]+)\s+)*)theorem\s+(\w+)\s*(.*?)\s*:=\s*by\s*',text,re.S)
  assert m and obj['source']==q['subset']
  opens,name,s=m[1].strip(),m[2],m[3]
  if 'big operator in to ∈' in q.get('syntax_port',[]):
   assert '∫' not in s
   prev=s;s=re.sub(r'\b(?:in)(?=\s)','∈',s)
   assert s!=prev and prev.count(' in ')==s.count('∈')-prev.count('∈')
   ops.append('legacy big operator in → ∈')
  if 'name anonymous binder' in q.get('syntax_port',[]):
   before=s
   names=iter(range(1,100));s=re.sub(r'\(\s*_\s*:',lambda _:'(anonHyp'+str(next(names))+' :',s);assert s!=before
   ops.append('anonymous binder named, checked by Iff.rfl')
  where=f'FormalMATH_all.json[{i}].autoformalization';url=FORMAL
 assert sha(text)==q['raw_sha'] and name==q['src_name'] and opens==open_lines(q) and check_open(opens),j
 assert safe(s) and full(parse_statement(s))==full(q),j
 for k in ('decl_sha','alpha_sha','skeleton_sha'):assert stamp(q)[k]==q[k]
 rec=dict(id=j,source=q['source'],subset=q['subset'],source_key=where,url=url,src_name=name,raw_sha=sha(text),decl_sha=q['decl_sha'],port=ops,open_sha=sha(opens))
 return rec,before
def audit(items,run=True):
 source=inputs();lit=[];parts=['import Mathlib\nset_option autoImplicit false\nset_option Elab.async false\nopen scoped Real Nat Topology Polynomial BigOperators\n']
 for q in sorted(items,key=lambda q:q['id']):
  rec,old=trace(q,source);lit.append(rec)
  if old:
   assert q['id'] in {'M040','M099','F1336','F0019'}
   if q['id']=='M040':
    old=' '.join(old.split()).replace(':= (Nat.Prime) P (',':= (Nat.Prime); P (')
   left=' '.join(old.split())
   if q['id'].startswith('M'):
    # Original lets are whitelisted verbatim above. The remainder is already restricted.
    assert ' '.join(left.split()).startswith(q['binders']+' : let')
    orig='∀ '+q['binders']+', ('+'let'+left.split(' : let',1)[1]+')'
   else:
    assert safe(left)
    # Only binder names change. Compare the entire quantified types definitionally.
    orig='∀ '+q['binders'].replace('anonHyp1','_')+', ('+q['goal']+')'
   target='∀ '+q['binders']+', ('+q['goal']+')'
   parts.append(f"section\n{open_lines(q)}\ntheorem Port_{q['id']} : ({orig}) ↔ ({target}) := Iff.rfl\n#print axioms Port_{q['id']}\nend\n")
 code='\n'.join(parts)
 src=LEAN/'PortAudit.lean';log=ROOT/'logs/PortAudit.out'
 if run:
  src.write_text(code)
  with log.open('w') as w:subprocess.run([str(LEAN/'runlean'),src.name],cwd=LEAN,stdout=w,stderr=subprocess.STDOUT,env={'PATH':'/usr/bin:/bin'},check=True)
  write_rows(AUDIT/'provenance.jsonl',lit)
 else:assert src.read_text()==code and list(rows(AUDIT/'provenance.jsonl'))==lit
 s=log.read_text()
 assert 'error' not in s and 'sorry' not in s and 'axiom' in s
 assert s.count('Port_')==len(parts)-1
 print('traced',len(lit),'definitional comparisons',len(parts)-1)
 return lit
if __name__=='__main__':
 if sys.argv[1:]==['pre']:
  from review import eligible
  audit(eligible().values())
 else:audit(list(rows(WORK/'selected.jsonl')))
