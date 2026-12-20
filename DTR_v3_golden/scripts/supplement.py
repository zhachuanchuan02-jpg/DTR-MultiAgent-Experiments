"""Additional v3 parses, syntax-only port of old big-operator notation and anon binders."""
from inventory import *
from candidates import *
def upgrade(q):
 before=full(q);ren=[]
 s=re.sub(r"\b(in)\b(?=\s)",'∈',before) if re.search('∑|∏',before) else before
 if s!=before:
  ren+=['big operator in to ∈']
  assert parse_statement(s);q.update(parse_statement(s))
 if ren:q['syntax_port']=ren
 return stamp(q)
def more():
 seen={q['id'] for q in rows(WORK/'source_local.jsonl')}
 for i,x in enumerate(json.load(open(V2/'data/FormalMATH_all.json'))):
  j=f'F{i:04d}'; raw=x['autoformalization']
  if j in seen or not isinstance(raw,str):continue
  m=re.fullmatch(r'\s*(?:import Mathlib(?:\.[\w.]+)?\s+)+((?:(?:open (?:scoped )?[\w. ]+)\s+)*)theorem\s+(\w+)\s*(.*?)\s*:=\s*by\s*',raw,re.S)
  if not m:continue
  s=m[3];n=0
  while re.search(r'\(\s*_\s*:',s):
   n+=1;s=re.sub(r'\(\s*_\s*:',f'(anonHyp{n} :',s,count=1)
  for q in build([(j,m[2],raw,s,'FormalMATH-All',x['source'],m[1].strip())]):
   q=upgrade(q)
   if n:q.setdefault('syntax_port',[]).append('name anonymous binder')
   yield q
def prepare():
 current={q['id']:q for q in rows(WORK/'local.jsonl')}
 origin={q['id']:q for q in rows(WORK/'source_local.jsonl')}
 sel=[]
 for j,q in current.items():
  s=full(q)
  if re.search('∑|∏',s) and ' in ' in s and not re.search('[0-9]{3,}|∑.*∑|factorial|ℕ\+|digits|divisors|∫|Tendsto',s):
   sel.append(upgrade(origin[j]))
 sel+=list(more())
 items=get(sel)
 items=[q for q in items if not re.search(r'ℕ\+|Nat\.divisors|\.ncard|∫|[0-9]{4,}|\b(?:Icc|range) \d{3,}',full(q))]
 return items
if __name__=='__main__':
 items=prepare()
 print('extra',len(items))
 write_rows(WORK/'extra.jsonl',items)
 for q in [x for x in items if x['domain']=='dis'][:20]:print(show(q)[:145])
