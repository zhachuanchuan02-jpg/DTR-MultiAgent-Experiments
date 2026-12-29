"""Kernel-backed verification. No model-authored commands or headers.
Only tactics and one optional side-proposition are untrusted. Encapsulated
theorems are rechecked at every use, using the same binders as the target.
"""
import os, re, time, subprocess, selectors, textwrap, unicodedata, signal
from common import *
ENV=BASE/'lean_env'
AX={'propext','Classical.choice','Quot.sound'}
def declaration(q):
    return f"theorem DtrGoal {q['binders']} : {q['goal']} := by"
def seal(q):
    return {**q, 'decl_sha':sha(declaration(q))}
def check_target(q):
    require(sha(declaration(q))==q['decl_sha'],'target hash changed')
BANNED=re.compile(r"""(?:\b(?:sorry\w*|admit\w*|axiom\w*|assume|postulate|opaque|constant|noncomputable|unsafe|theorem|lemma|example|def|instance|namespace|section|end|import|prelude|variable|macro\w*|syntax|scoped|attribute|initialize|builtin_initialize|deriving|mutual|inductive|structure|class|open|export|command|elab\w*|run_\w+|set_option|include|omit|universe|notation|local|declare_syntax_cat|infix\w*|prefix|postfix|native_decide|nativeCompute|ofReduceBool|ofReduceNat|implemented_by|extern|eval\w*|unsafeCast|trustCompiler|irreducible_def|partial|decreasing_by|termination_by|Lean|IO|System|Lake|MetaM|TacticM|LeanSearch|leansearch|loogle|moogle|exact_search|bv_decide|bv_normalize|grind_lint|sleep|guard_msgs|Dtr\w*)\b|\+native\b|@[\[]|\bdecide\s*\+kernel|[\x60"«»\\]|/-|-/|--|\$|(?m:^\s*#))""",re.IGNORECASE)
REF=re.compile(r'(?<![\w.])L([1-6][1-4])(?!\w)')
def safe(s,kind):
    require(isinstance(s,str) and 0<len(s.strip())<= (360 if kind=='goal' else 9000),'empty or oversize '+kind)
    if kind=='goal':
        require('\n' not in s and ':=' not in s and not REF.search(s) and ';' not in s,'invalid side proposition')
        require(not re.search(r'\bby\b',s),'embedded tactic')
    require(not any(unicodedata.category(c) in ('Cf','Cc','Cs') and c!='\n' for c in s),'control characters')
    require(not BANNED.search(s) and not re.search(r'(?i)\b(?:runTac|exact\?|suggest_tactics|aesop\?|by_elab|elabTerm|compile_inductive|init_quot|IO|unsafePerformIO|export|unseal|unlock|seal|trace_state|guard_target|guard_hyp|importModules|dbg_trace|grind\?|uncheckedCast|axiom|runCmd)\b|#|%\{|<%|^\s*where\b',s,re.M),'forbidden syntax')
    return s.strip('\n')
def norm_body(s):
    require(not re.search(r'\b(sorry\w*|admit\w*|axiom)\b',s,re.I),'forbidden placeholder')
    s=textwrap.dedent('\n'.join(x.split('--',1)[0].rstrip() for x in s.replace('\t','  ').splitlines())).strip('\n')
    return safe(s,'body')
def prepare(q,body,visible=None,side=None):
    check_target(q)
    visible=visible or {}
    name='DtrGoal'
    if side:
        name='DtrLemma'+side[0][1:]
        require(bool(REF.fullmatch(side[0])) and side[0] not in visible,'bad lemma id')
        safe(side[1],'goal')
    body=norm_body(body)
    ids=list(dict.fromkeys(m[0] for m in REF.finditer(body)))
    require(all(i in visible for i in ids),'unknown or invisible lemma')
    inputs={}
    for i in ids:
        card=visible[i]
        require(card['decl_sha']==q['decl_sha'] and card['id']==i,'different lemma universe')
        for sub in card['items']:
            require(sub['name'].startswith('DtrLemma'),'corrupt dependency')
            if sub['name'] in inputs:require(sub==inputs[sub['name']],'conflicting dependency')
            inputs[sub['name']]=sub
    args=' '.join(q.get('args',[]))
    expanded=REF.sub(lambda m:"(@DtrLemma"+m[1]+(" "+args if args else "")+")",body)
    item=dict(name=name,binders=q['binders'],goal=side[1] if side else q['goal'],body=textwrap.indent(expanded,'  '))
    return dict(mode='verify',extra=q['opens'],items=[*inputs.values(),item])
def source(job):
    return 'import Mathlib\nset_option autoImplicit false\nset_option maxHeartbeats 450000\nset_option maxRecDepth 2000\nopen scoped Real Nat Topology Polynomial BigOperators\n' + job['extra'] + '\n' + ''.join(
        f"theorem {a['name']} {a['binders']} : {a['goal']} := by\n{a['body']}\n#print axioms {a['name']}\n" for a in job['items'])
def require_mathlib():
    # One exact read check. Never search for an alternative installation or invoke Lake.
    cache=ROOT.parent/'DTR_v2_lean_step5/lean_env/mathlib/.lake/build/lib/lean/Mathlib.olean'
    try:
        with cache.open('rb') as f:
            require(bool(f.read(1)),'empty precompiled Mathlib.olean')
    except OSError as err:
        raise Block(f'required precompiled Mathlib.olean unavailable (errno {err.errno}); no download or rebuild') from err

class Worker:
    def __init__(self): self.proc=None
    def __enter__(self): self.start();return self
    def __exit__(self,*_): self.close()
    def start(self):
        self.close()
        require_mathlib()
        self.proc=subprocess.Popen([str(ENV/'runlean'),'--run','WorkerExact.lean'],cwd=ENV,
            stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True,bufsize=0,
            env={'HOME':str(ENV/'home'),'TMPDIR':str(ENV/'tmp'),'PATH':'/bin:/usr/bin','LANG':'en_US.UTF-8'})
        self.buf=b''
        try:
            if self.recv(900)!='DTR_READY': raise RuntimeError('Lean initialization failure')
        except BaseException:
            self.close()
            raise
    def recv(self,seconds):
        end=time.monotonic()+seconds
        with selectors.DefaultSelector() as sel:
            sel.register(self.proc.stdout,selectors.EVENT_READ)
            while True:
                if b'\n' not in self.buf:
                    if time.monotonic()>=end or not sel.select(max(0,end-time.monotonic())): raise TimeoutError('lean timeout')
                    b=os.read(self.proc.stdout.fileno(),8192)
                    if not b: raise RuntimeError('Lean process exit')
                    self.buf+=b
                    if len(self.buf)>2**21: raise RuntimeError('Lean excessive output')
                    continue
                line,self.buf=self.buf.split(b'\n',1)
                s=line.decode('utf-8','replace').strip()
                if s!='DTR_READY' and not s.startswith('DTR_RESULT ') and seconds>=600: print(s[:240],flush=True)
                if s=='DTR_READY' or s.startswith('DTR_RESULT '):return s
    def close(self):
        if self.proc:
            try:self.proc.stdin.close();self.proc.wait(timeout=3)
            except Exception:
                try:os.killpg(self.proc.pid,signal.SIGKILL);self.proc.wait()
                except OSError:pass
            self.proc.stdout.close()
            self.proc=None
    def raw(self,job):
        if self.proc is None: self.start()
        t=time.monotonic()
        try:
            self.proc.stdin.write((canonical(job)+'\n').encode())
            r=json.loads(self.recv(300).removeprefix('DTR_RESULT '))
        except TimeoutError:
            # Discard the process and its late reply. Startup failures still propagate.
            self.close()
            return dict(ok=False,error='lean timeout (300s)',seconds=round(time.monotonic()-t,4))
        except Exception:
            self.close()
            raise
        if r.get('error')=='worker exception':raise RuntimeError('Lean worker exception')
        if r.get('ok'):
            require([x['name'] for x in r['proofs']]==[x['name'] for x in job['items']],'missing proof')
            require(all(set(x['axioms'])<=AX for x in r['proofs']),'axiom filter mismatch')
        return {**r,'seconds':round(time.monotonic()-t,4)}
    def verify(self,q,body,visible=None,side=None):
        try: job=prepare(q,body,visible,side)
        except ValueError as e: return dict(ok=False,error='safety: '+str(e),seconds=0)
        r=self.raw(job)
        if not r['ok']:return r
        proof=r['proofs'][-1]
        if not side and 'type_hash' in q:require(q['type_hash']==proof['type_hash'],'elaborated target drift')
        semantic=['L'+n[8:] for n in proof['deps']]
        lexical=sorted({m[0] for m in REF.finditer(norm_body(body))})
        require(set(semantic)<=set((visible or {}).keys()),'unexpected kernel dependency')
        for item,audit in zip(job['items'][:-1],r['proofs'][:-1]):
            require(item['binders']==q['binders'] and item['name']==audit['name'],'dependency type mismatch')
        decl="theorem "+proof['name']+" "+q['binders']+" : "+job['items'][-1]['goal']+" := by"
        if not side:require(sha(decl)==q['decl_sha'],'goal seal')
        return {**r,'items':job['items'],'source_sha':sha(source(job)),'decl_sha':q['decl_sha'],
                'direct':sorted(set(semantic)|set(lexical)) if side else semantic,
                'lexical':lexical,'semantic':semantic,'exact_decl':sha(decl)}

def category(v):
    if not v: return 'no_fact'
    if v['ok']: return 'accepted'
    msg=v.get('error','').lower()
    if 'safety:' in msg or 'withheld' in msg or 'identical' in msg: return 'policy'
    if 'heartbeat' in msg or 'recursion depth' in msg or 'timeout' in msg: return 'resource'
    if 'no proof' in msg: return 'empty'
    if 'axioms' in msg or 'placeholder' in msg or 'kernel' in msg: return 'kernel'
    if 'unexpected' in msg or 'body:' in msg or 'statement:' in msg: return 'syntax'
    return 'tactic'

def lean_version():
    private_runtime()
    require_mathlib()
    version=subprocess.check_output([str(ENV/'runlean'),'--version'],cwd=ENV,text=True,
        env={'PATH':'/bin:/usr/bin','HOME':str(ENV/'home'),'TMPDIR':str(ENV/'tmp')}).strip()
    require('version 4.33.1' in version and version==read(ROOT/'audit/stage0.json')['version'],'Lean version changed')
    return version

class LeanPool:
    """Four independent resident Lean processes. Every job starts from the original import."""
    def __init__(self):
        import queue,concurrent.futures
        self.pool=concurrent.futures.ThreadPoolExecutor(max_workers=4)
        self.available=queue.Queue()
        self.workers=[]
    def __enter__(self):
        # A single cold import at a time limits transient elaboration and paging.
        # Once ready, the four persistent processes serve independently.
        try:
            for index in range(4):
                w=Worker()
                self.workers.append(w)
                w.start()
                self.available.put(w)
                print('Lean 4.33.1 ready',index+1,'/ 4',flush=True)
        except BaseException:
            self.__exit__()
            raise
        return self
    def submit(self,fn,*args):
        def call():
            worker=self.available.get()
            try:return fn(worker,*args)
            finally:self.available.put(worker)
        return self.pool.submit(call)
    def __exit__(self,*_):
        self.pool.shutdown(wait=True)
        for w in self.workers:w.close()
