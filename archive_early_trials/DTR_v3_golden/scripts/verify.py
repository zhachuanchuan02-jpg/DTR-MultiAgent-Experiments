"""Local Mathlib worker. No network, model or prompt interface. Reuse imports only."""
from common import *
from candidates import check_open
import argparse,subprocess,selectors,time,signal,threading,concurrent.futures as cf
def proof_safe(s):
 if not s.startswith('by\n') or len(s)>6000:return False
 return not re.search(r'(?:--|/-|-/|[\x00-\x08\x0b-\x1f"`#$@\\]|\b(?:sorry\w*|admit|axiom|native_decide|decide\s*\+native|of_decide_eq_true|implemented_by|unsafe\w*|extern|elab\w*|run_\w*|set_option|set_\w*|initialize|macro\w*|import|declare\w*|syntax|instance|theorem|def|example|lemma|deriving|attribute|builtin\w*|IO|System|Lean|trace\w*|exact\?|apply\?|library_search|hint|grind\?|aesop\?|search\w*|suggest\w*|loogle|leansearch|plausible|bv_decide|eval\w*|debug\w*|panic)\b|[\u200b-\u200f\u202a-\u202e\u2066-\u2069])',s)
def request(q,op,proof=''):
 assert safe(full(q)) and check_open(open_lines(q)) and decl(q)==decl(parse_statement(full(q)))
 assert op in {'screen','type','proof'}
 if op=='proof':assert proof_safe(proof)
 return dict(op=op,goal=q['goal'],binders=q['binders'],opens=open_lines(q),proof=proof)
def passed(r,op):
 if not r.get('ok') or not r.get('type_hash') or not set(r['statement_axioms'])<=AX:return False
 if op=='type':return True
 if op=='screen':
  return set(r['tests'])==set(TACTICS) and all(v['kind']=='fail' and not v['ok'] and v.get('error') for v in r['tests'].values())
 return r['result']['ok'] and r['result']['kind']=='pass' and set(r['result']['axioms'])<=AX
class Worker:
 def __init__(self):self.p=None
 def start(self):
  self.close()
  self.p=subprocess.Popen([str(LEAN/'runlean'),'--run','Check.lean'],cwd=LEAN,env={'PATH':'/usr/bin:/bin','HOME':str(LEAN/'home'),'TMPDIR':str(LEAN/'tmp')},stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,bufsize=0,start_new_session=True)
  self.sel=selectors.DefaultSelector(); self.sel.register(self.p.stdout,selectors.EVENT_READ)
  self.buf=b''; self.get(b'DTR_READY',1800)
 def close(self):
  if self.p:
   self.p.stdin.close()
   try:self.p.wait(timeout=10)
   except subprocess.TimeoutExpired:
    os.killpg(self.p.pid,signal.SIGKILL); self.p.wait()
   self.p.stdout.close();self.sel.close();self.p=None
 def get(self,prefix,timeout):
  end=time.monotonic()+timeout
  while True:
   while b'\n' not in self.buf:
    delay=end-time.monotonic()
    if delay<=0 or not self.sel.select(delay):raise TimeoutError('worker wall')
    data=os.read(self.p.stdout.fileno(),65536)
    if not data:raise EOFError('closed pipe')
    self.buf+=data
   t,self.buf=self.buf.split(b'\n',1)
   if t.startswith(prefix):return t[len(prefix):]
 def run(self,job):
  if not self.p:self.start()
  self.p.stdin.write((line(job)+'\n').encode())
  try:return json.loads(self.get(b'DTR_RESULT ',90 if job['op']=='proof' else 600))
  except (EOFError,TimeoutError,BrokenPipeError) as ex:
   self.close();return dict(ok=False,kind=type(ex).__name__)
def execute(tasks,out,n=2,shared=None):
 assert not shared or n==1
 assert 1<=n<=3
 done={r['job_sha'] for r in rows(out)} if out.exists() else set()
 pending=[]
 for q,op,proof in tasks:
  job=request(q,op,proof);k=sha(line([q['id'],job,file_digest]))
  if k not in done:pending.append((q,job,k));done.add(k)
 print('pending',len(pending),flush=True)
 if not pending:return
 lock=threading.Lock();c=collections.Counter()
 def run(group):
  worker=shared or Worker()
  try:
   if not shared:worker.start()
   for q,j,k in group:
    t=time.monotonic(); r=worker.run(j);dt=round(time.monotonic()-t,4)
    meta=dict(id=q['id'],decl_sha=q['decl_sha'],op=j['op'],job_sha=k,checker_sha=file_digest,seconds=dt,pass_check=passed(r,j['op']))
    if j['op']=='proof':meta['proof_sha']=sha(j['proof'])
    if j['op']=='screen':
     for v in r.get('tests',{}).values():
      if 'error' in v:
       msg=v.pop('error');v['error_sha']=sha(msg);v['head']=msg.splitlines()[0][:155] if msg else ''
    with lock:
     c['total']+=1;c[meta['op']]+=meta['pass_check']
     w.write(line(dict(**meta,**r))+'\n');w.flush()
     if c['total']%100==0:print(dict(c),flush=True)
  finally:
   if not shared:worker.close()
 with open(out,'a') as w,cf.ThreadPoolExecutor(max_workers=n) as pool:
  list(pool.map(run,[pending[i::n] for i in range(min(n,len(pending)))]))
 print(dict(c),flush=True)
file_digest=file_sha(LEAN/'Check.lean')
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--history',action='store_true');p.add_argument('--input',default='local');p.add_argument('--n',type=int,default=2);p.add_argument('--take',type=int,default=0);p.add_argument('--output',default='screen');p.add_argument('--op',default='screen');a=p.parse_args()
 batch=[]
 if a.history:batch.extend((q,'type','') for q in rows(AUDIT/'history_all.jsonl'))
 if a.input!='none':
  ts=list(rows(WORK/(a.input+'.jsonl')))
  if a.take:ts=ts[:a.take]
  batch.extend((q,a.op,q.get('proof','') if a.op=='proof' else '') for q in ts)
 execute(batch,WORK/(a.output+'.jsonl'),a.n)
