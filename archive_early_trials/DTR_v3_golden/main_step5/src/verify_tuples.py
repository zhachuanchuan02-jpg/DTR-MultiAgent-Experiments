"""Kernel-backed verification. No model-authored commands or headers.
Only tactics and one optional side-proposition are untrusted. Encapsulated
theorems are rechecked at every use, using the same binders as the target.
"""
import os, re, time, subprocess, selectors, textwrap, unicodedata, signal
from base import *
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
class Worker:
    def __init__(self,exact=True): self.proc=None; self.exact=exact
    def __enter__(self): self.start();return self
    def __exit__(self,*_): self.close()
    def start(self):
        self.close()
        self.proc=subprocess.Popen([str(ENV/'runlean'),'--run','WorkerExact.lean' if self.exact else 'Worker.lean'],cwd=ENV,
            stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True,bufsize=0,
            env={'HOME':str(Path.home()),'PATH':'/bin:/usr/bin','LANG':'en_US.UTF-8'})
        self.buf=b''
        if self.recv(600)!='DTR_READY': raise RuntimeError('Lean initialization failure')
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
            r=json.loads(self.recv(140).removeprefix('DTR_RESULT '))
        except Exception:
            self.close()
            raise
        if r.get('error')=='worker exception':raise RuntimeError('Lean worker exception')
        if r.get('ok') and job['mode']!='static':
            require([x['name'] for x in r['proofs']]==[x['name'] for x in job['items']],'missing proof')
            require(all(set(x['axioms'])<=AX for x in r['proofs']),'axiom filter mismatch')
        return {**r,'seconds':round(time.monotonic()-t,4)}
    def static(self,q):
        check_target(q)
        return self.raw(dict(mode='static',extra=q['opens'],items=[dict(name='DtrGoal',binders=q['binders'],goal=q['goal'],body='')]))
    def verify(self,q,body,visible=None,side=None):
        try: job=prepare(q,body,visible,side)
        except ValueError as e: return dict(ok=False,error='safety: '+str(e),seconds=0)
        r=self.raw(job)
        if not r['ok']:return r
        proof=r['proofs'][-1]
        if not side and 'type_hash' in q and q['type_hash']!=proof['type_hash']:
            # The elaborator may reuse a compiled pattern matcher from a predecessor.
            # Require the original declaration AND the same proof with local facts
            # elaborated after the target. Never change the recorded raw fingerprint.
            require(len(job['items'])>1 and self.exact and (q['id'],q['type_hash']) in {('M118','1812251261'),('M099','3287000226')},'unexplained type drift')
            first=self.static(q)
            require(first.get('ok') and first.get('type_hash')==q['type_hash'],'original fingerprint mismatch')
            a=job['items'][-1].copy()
            a['body']=''.join('  have '+x['name']+' '+x['binders']+' : '+x['goal']+' := by\n'+textwrap.indent(x['body'],'  ')+'\n' for x in job['items'][:-1])+a['body']
            local=dict(job,items=[a]);actual=self.raw(local)
            require(actual.get('ok') and actual['proofs'][-1]['type_hash']==q['type_hash'],'inline target mismatch')
            r['local_check']=dict(locked=first['type_hash'],proof=actual['proofs'][-1],source_sha=sha(source(local)))
        if self.exact:
            semantic=['L'+n[8:] for n in proof['deps']]
            # Retain the syntactic visibility check as well. Even an unused
            # expression can require a private declaration to elaborate.
            release=sorted(set(semantic)|{m[0] for m in REF.finditer(body)}) if side else semantic
            return {**r,'items':job['items'],'source_sha':sha(source(job)),'decl_sha':q['decl_sha'],
                    'direct':release,'semantic':semantic}
        return {**r,'items':job['items'],'source_sha':sha(source(job)),'decl_sha':q['decl_sha'],
                'direct':['L'+n[8:] for n in proof['deps']]}
