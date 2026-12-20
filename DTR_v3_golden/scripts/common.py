"""Local-only constants. All outputs go below the project root."""
from pathlib import Path
import json,hashlib,re,collections,csv,sys,os
ROOT=Path(__file__).resolve().parents[1]
V2=ROOT.parent/'DTR_v2_lean_step5'
WORK=ROOT/'offline/work'
AUDIT=ROOT/'audit'
POOL=ROOT/'pool'
LEAN=ROOT/'lean_env'
TACTICS='simp omega linarith ring norm_num nlinarith positivity rfl'.split()
AX={'propext','Classical.choice','Quot.sound'}
DOMAINS=['alg','num','dis','fun']
LABEL=dict(zip(DOMAINS,['代数与不等式','数论','组合与离散','函数与分析']))
def line(x):return json.dumps(x,ensure_ascii=False,separators=(',',':'),sort_keys=True)
def sha(x):return hashlib.sha256(x if isinstance(x,bytes) else x.encode()).hexdigest()
def file_sha(p):return sha(Path(p).read_bytes())
def rows(p):
 with open(p,encoding='utf8') as f:
  for t in f:
   if t.strip():yield json.loads(t)
def write_rows(p,it):
 with open(p,'w',encoding='utf8') as w:
  for q in it:w.write(line(q)+'\n')
def write_csv(p,ls,columns=None):
 ls=list(ls)
 with open(p,'w',encoding='utf8',newline='') as w:
  out=csv.DictWriter(w,fieldnames=columns or list(ls[0]),extrasaction='ignore',lineterminator='\n')
  out.writeheader()
  for x in ls:out.writerow({k:line(v) if isinstance(v,(list,dict)) else v for k,v in x.items()})
def dump(p,x):Path(p).write_text(json.dumps(x,ensure_ascii=False,indent=2,sort_keys=True)+'\n')
def csvrows(p):
 with open(p,encoding='utf8',newline='') as f:yield from csv.DictReader(f)
def decl(q):return "theorem DtrGoal "+q['binders']+" : "+q['goal']+" := by"
def normal(q,digits=False):
 s=q['binders']+' : '+q['goal']
 for i,a in enumerate(q['args']):s=re.sub(r'(?<![\w.])'+re.escape(a)+r"(?![\w'])",lambda _: 'V'+chr(65+i),s)
 if digits:s=re.sub(r'\d+','N',s)
 return re.sub(r'[(){}\s]','',s)
def parse_statement(s):
 s=' '.join(s.split());b=[];args=[]
 while s and s[0] in '({':
  dep=0
  for i,c in enumerate(s):
   if c in '({[':dep+=1
   if c in ')}]':dep-=1
   if dep==0:break
  if dep or ':' not in s[:i]:return
  vs=s[1:i].split(':',1)[0].strip().split()
  if not vs or any(not re.fullmatch(r"[a-zA-ZΑ-Ωα-ω][\w₀-₉']*",v) for v in vs):return
  args+=vs;b.append(s[:i+1]);s=s[i+1:].strip()
 if not s.startswith(':') or not s[1:].strip() or len(args)!=len(set(args)):return
 return dict(binders=' '.join(b),goal=s[1:].strip(),args=args)
def stamp(q):
 return dict(q,decl_sha=sha(decl(q)),alpha_sha=sha(normal(q)),skeleton_sha=sha(normal(q,True)))
def safe(s):
 s=s.replace(" \ "," ∖ ")
 return not re.search(r'--|/-|-/|\b(?:by|def|sorry|admit|axiom|theorem|example|set_option|where|let|run_tac|elab|unsafe|open|native_decide|answer|macro|syntax|do|import|instance|set_option|attribute|opaque|deriving|builtin_initialize|initialize|implemented_by|unsafeCast|IO|Lean|System|debug|trace|panic|sorryAx)\b|[;"`#\\@$]|:=|\?_\b|[\u200b-\u200f\u202a-\u202e\u2066-\u2069]',s)
def full(q):return q['binders']+' : '+q['goal']
def show(q):return q['id']+' '+full(q)
def open_lines(q):return q.get('opens','')
def clean_history_ids():return {q['id'] for q in rows(AUDIT/'history_all.jsonl')}
KEYS=('id','decl_sha','alpha_sha','skeleton_sha','src_name','raw_sha','type_hash','type_alpha','type_shape')
def bank(items):
 values={k:set() for k in KEYS}
 for x in items:register(values,x)
 return values
def register(b,q):
 for k in b:
  if q.get(k):b[k].add(str(q[k]))
def collision(b,q):return [k for k in b if q.get(k) and str(q[k]) in b[k]]
