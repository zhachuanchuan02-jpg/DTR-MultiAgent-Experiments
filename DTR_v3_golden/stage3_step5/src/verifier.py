"""Kernel-backed verification. No model-authored commands or headers.
Only tactics and one optional side-proposition are untrusted. Encapsulated
theorems are rechecked at every use, using the same binders as the target.
"""
import os, re, time, subprocess, selectors, textwrap, unicodedata, signal
from pathlib import Path
import json, hashlib
from concurrent.futures import ThreadPoolExecutor
from queue import Queue
ROOT=Path(__file__).resolve().parents[1]
def require(ok, msg):
    if not ok:raise ValueError(msg)
def canonical(x):return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False)
def sha(x):return hashlib.sha256((x if isinstance(x,str) else canonical(x)).encode()).hexdigest()

ENV=ROOT/'lean_env'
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
    require(not BANNED.search(s),'forbidden syntax')
    return s.strip('\n')
def norm_body(s):
    # Do not pass comments to Lean. In particular the executable language
    # excludes quoted strings and block comments.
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

def lean_environment():
    return dict(PATH='/usr/bin:/bin',LANG='en_US.UTF-8',HOME=str(ENV/'home'),TMPDIR=str(ENV/'tmp'))

def version():
    s=subprocess.check_output([str(ENV/'runlean'),'--version'],text=True,cwd=ENV,env=lean_environment(),timeout=30).strip()
    require(s.startswith('Lean (version 4.33.1,'),'Lean version')
    return s

class Worker:
    script='WorkerExact.lean'
    def __init__(self): self.proc=None
    def __enter__(self): self.start();return self
    def __exit__(self,*_): self.close()
    def start(self):
        self.close()
        self.proc=subprocess.Popen([str(ENV/'runlean'),'--run',self.script],cwd=ENV,
            stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True,bufsize=0,
            env=lean_environment())
        self.buf=b''
        try:require(self.recv(600)=='DTR_READY','Lean initialization failure')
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
                if s=='DTR_READY' or s.startswith('DTR_RESULT '):return s
    def close(self):
        if self.proc:
            try:self.proc.stdin.close();self.proc.wait(timeout=4)
            except Exception:
                try:os.killpg(self.proc.pid,signal.SIGKILL)
                except OSError:pass
                self.proc.wait()
            self.proc.stdout.close()
            self.proc=None
    def transact(self,job):
        if self.proc is None:self.start()
        try:
            data=(canonical(job)+'\n').encode()
            written=0
            while written<len(data):
                n=self.proc.stdin.write(data[written:])
                if not n:raise RuntimeError('Lean input closed')
                written+=n
            s=self.recv(900)
            if not s.startswith('DTR_RESULT '):raise RuntimeError('Lean framing')
            r=json.loads(s.removeprefix('DTR_RESULT '))
            if r.get('error')=='worker exception':raise RuntimeError('Lean worker exception')
            return r
        except BaseException:self.close();raise
    def raw(self,job):
        t=time.monotonic()
        r=self.transact(job)
        if r.get('ok') and job['mode']!='static':
            require([x['name'] for x in r['proofs']]==[x['name'] for x in job['items']],'missing proof')
            require(all(set(x['axioms'])<=AX and x['forallKernel'] for x in r['proofs']),'axiom/kernel mismatch')
        return {**r,'seconds':round(time.monotonic()-t,4)}
    def static(self,q):
        check_target(q)
        r=self.raw(dict(mode='static',extra=q['opens'],items=[dict(name='DtrGoal',binders=q['binders'],goal=q['goal'],body='')]))
        if r['ok']:
            require(r['forallKernel'],'static kernel mismatch')
            if 'type_hash' in q:require(r['type_hash']==q['type_hash'],'static fingerprint mismatch')
        return r
    def verify(self,q,body,visible=None,side=None):
        check_target(q)
        try: job=prepare(q,body,visible,side)
        except ValueError as e: return dict(ok=False,error='safety: '+str(e),seconds=0)
        r=self.raw(job)
        if not r['ok']:return r
        proof=r['proofs'][-1]
        if not side:
            # Matcher constants may be interned with an earlier lemma's name.
            # The clean signature and in-context proof are checked independently.
            require(proof['forallKernel'] is True and proof.get('base_type_hash')==q['type_hash'],'clean target drift')
            if len(job['items'])==1:
                require(proof['type_hash']==q['type_hash'],'elaborated target drift')
        semantic=['L'+n[8:] for n in proof['deps']]
        release=sorted(set(semantic)|{m[0] for m in REF.finditer(body)}) if side else semantic
        return {**r,'items':job['items'],'source_sha':sha(source(job)),'decl_sha':q['decl_sha'],
                'direct':release,'semantic':semantic}

class AuditWorker(Worker):
    """Independent Lean checker for previously accepted proof items only.
    Verify claims after reconstructing and binding them to the reply, visible
    dependencies, locked declaration, and the claimed kind and lemma name.
    """
    script='CertifyNamed.lean'
    def certify(self,q,claim):
        check_target(q)
        require(claim['ok'] and q['decl_sha']==claim['decl_sha'],'unbound claim')
        items=claim['items']
        require(sha(source(dict(extra=q['opens'],items=items)))==claim['source_sha'],'source drift')
        a=items[-1];names=[x['name'] for x in items]
        require(len(set(names))==len(names)==len(claim['proofs']),'item identities')
        require(all(x['binders']==q['binders'] for x in items),'binders changed')
        for t in items:
            if t['name']=='DtrGoal':
                require(t is a and t['goal']==q['goal'],'wrong complete declaration')
                original=claim['proofs'][-1]
                require(original.get('forallKernel') is True,'original kernel check missing')
                if len(items)==1 or 'base_type_hash' not in original:
                    # A legacy report was issued only after literal equality with the lock.
                    require(original['type_hash']==q['type_hash'],'locked type mismatch')
                if 'base_type_hash' in original:
                    require(original['base_type_hash']==q['type_hash'],'recorded base type mismatch')
            else:
                require(re.fullmatch(r'DtrLemma[1-5][1-4]',t['name']),'bad lemma')
                safe(t['goal'],'goal')
            # Allow only verifier-generated local dependency references.
            args=' '.join(q.get('args',[]))
            ref_pattern=r'\(@DtrLemma([1-5][1-4])'+(' '+re.escape(args) if args else '')+r'\)'
            raw=re.sub(ref_pattern,r'L\1',textwrap.dedent(t['body']))
            safe(raw,'body')
        header=f"theorem {a['name']} {q['binders']} : {a['goal']} := by"
        require(sha(header)==claim['exact_decl'],'claim header drift')
        arg=q['binders']
        goal=a['goal']
        job=dict(tag=claim['source_sha'],
            scope="open scoped Real Nat Topology Polynomial BigOperators\n"+q['opens']+'\n',
            spec=('∀ '+arg+', ' if arg else '')+goal,
            header=f'theorem DtrAuditHeader {arg} : ({goal}) ↔ ({goal}) := Iff.rfl\n',
            code=''.join(f"theorem {x['name']} {arg} : {x['goal']} := by\n{x['body']}\n" for x in items),names=names)
        r=self.transact(job)
        require(r['ok'] and r['tag']==job['tag'] and r['literalHeader'] and r['forallKernel'],'independent certification failed')
        if a['name']=='DtrGoal':
            require(r.get('base_type_hash')==q['type_hash'] and r['forallKernel'] is True,'audited base type mismatch')
        require(len(r['reports'])==len(items),'missing audit proof')
        for t,orig,aud in zip(items,claim['proofs'],r['reports']):
            require(t['name']==orig['name']==aud['name'] and aud['type_hash']==orig['type_hash'],'recompiled type mismatch')
            require(set(aud['axioms'])==set(orig['axioms'])<=AX and aud['deps']==orig['deps'],'recompiled axiom or dependency mismatch')
        return r

class Pool:
    """Exactly n owned Lean subprocesses, each accepting one job at a time."""
    def __init__(self,n=3,audit=False):
        require(1<=n<=3,'Lean worker count')
        self.all=[(AuditWorker if audit else Worker)() for _ in range(n)]
        self.audit=audit
        self.workers=Queue()
    def __enter__(self):
        self.threads=ThreadPoolExecutor(max_workers=len(self.all),thread_name_prefix='stage3-lean')
        try:
            # Import Mathlib serially to avoid concurrent cold-cache pressure on 16 GiB hosts.
            for w in self.all:w.start()
            self.pids=[w.proc.pid for w in self.all]
            for w in self.all:self.workers.put(w)
            return self
        except BaseException:self.__exit__();raise
    def __exit__(self,*_):
        self.threads.shutdown(wait=True,cancel_futures=True)
        for w in self.all:w.close()
    def call(self,fn,*args):
        def dispatch():
            w=self.workers.get()
            try:
                for i in range(2):
                    try:return fn(w,*args)
                    except (RuntimeError,TimeoutError,BrokenPipeError):
                        w.close()
                        if i:raise
            finally:self.workers.put(w)
        return self.threads.submit(dispatch)
    def submit(self,job,*args):
        require(not self.audit,'certifier cannot generate events')
        from protocol import solve_and_card
        return self.call(solve_and_card,*args)
