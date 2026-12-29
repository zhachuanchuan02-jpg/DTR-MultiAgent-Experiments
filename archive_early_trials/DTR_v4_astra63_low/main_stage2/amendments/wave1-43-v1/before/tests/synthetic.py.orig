"""Test-only in-process transport, real scheduler, synthetic virtual time, no subprocess."""
from common import *
from protocol import SMALL
from verifier import seal,prepare,source,safe
from collections import Counter
import random
from concurrent.futures import Future

def synthetic_inputs(p):
    qs={}
    for row in p['index']:
        q=dict(SMALL,assignment={'roles':row['roles']},id=row['id'],domain=row['domain'],type_hash='3181628533')
        qs[q['id']]=q
        row.update(decl_sha=q['decl_sha'],type_hash=q['type_hash'])
    return qs

def solved_ids(p,n=103):
    if n==72:return set()
    if n==120:loss=[12]*4
    elif n==103:loss=[8,8,8,7]
    else:raise ValueError(n)
    return {x['id'] for x in p['index'] if x['domain_rank']<=loss[DOM.index(x['domain'])]}

RECONNECT='Reconnecting... 1/5 (exceeded retry limit, last status: 429 Too Many Requests)'

def jsonwire(tid,text,used=9,err=None,fields=True,reconnect=False):
    events=[dict(type='thread.started',thread_id=tid),dict(type='turn.started')]
    if reconnect:events.append(dict(type='error',message=RECONNECT))
    if err:
        events+=[dict(type='turn.failed',error=err)]
    else:
        u=dict(input_tokens=used+130,cached_input_tokens=used//2,output_tokens=used,reasoning_output_tokens=used//3)
        events+=[dict(type='item.completed',item=dict(type='agent_message',text=text)),dict(type='turn.completed',usage=u if fields else {})]
    return ''.join(canonical(e)+'\n' for e in events).encode()

class FakeWorker:
    def verify(self,q,body,visible=None,side=None):
        try:job=prepare(q,body,visible,side)
        except ValueError as e:return dict(ok=False,error='safety: '+str(e))
        if body not in ('rfl','exact Nat.le_refl n','exact L11','exact L21','exact L31','exact L41','exact L12','exact L22'):
            return dict(ok=False,error='synthetic tactic rejected')
        proofs=[]
        for item in job['items']:
            deps=re.findall(r'@([A-Za-z]+[0-9]{2})',item['body'])
            proofs.append(dict(name=item['name'],deps=deps,axioms=[],type_hash='3181628533' if not item['name'].startswith('DtrLemma') else '999'))
        leaf=job['items'][-1]
        refs=['L'+x[8:] for x in proofs[-1]['deps']]
        return dict(ok=True,items=job['items'],proofs=proofs,decl_sha=q['decl_sha'],source_sha=sha(source(job)),
            direct=refs,semantic=refs,lexical=refs,exact_decl=sha(f"theorem {leaf['name']} {leaf['binders']} : {leaf['goal']} := by"))

class FakePool:
    def submit(self,fn,*args):
        f=Future()
        try:f.set_result(fn(FakeWorker(),*args))
        except Exception as e:f.set_exception(e)
        return f

class Sim:
    virtual=True
    def __init__(self,p,mode,n=103,reverse=False,seed=0):
        self.plan=p
        self.mode=mode
        self.solved=solved_ids(p,n)
        self.t=PREVIOUS_RESET+200 if mode!='wave1' else PREVIOUS_RESET-300000
        self.reset=PREVIOUS_RESET+(604800 if mode!='wave1' else 0)
        self.pct=17 if mode=='wave1' else 1
        self.count=0;self.open={};self.max_active=0
        self.reverse=reverse;self.seed=seed;self.faults={};self.triggers={}
        self.sent=[]
        self.price=5/880
        self.offset=0
    def version(self):
        return dict(cli='synthetic',model=MODEL,effort='low',python='fixture',os='fixture',synthetic=True)
    def now(self):return self.t
    def answer(self,m):
        if m['kind']=='heartbeat':return 'OK'
        if m['kind']=='smoke':
            return 'TIP\nUse reflexivity.\nNOTE\nDirect.\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\nrfl'
        q=m['question'];r=m['round'];i=m['seat'];b=m['block'];a=m['arm']
        v=int(H('fixture',q,a,b,self.seed)[:10],16)
        win=(q in self.solved and r==1 and i==1) if b=='prefix' else (v%17<8 and ((r-3)*4+i-1==v//19%12 or v%41==0))
        fact=r<5 and i==1 and (b=='prefix' or v%7==0)
        goal='n ≤ n' if fact else 'NONE'
        proof='exact Nat.le_refl n' if fact else 'NONE'
        if r==2 and i==1 and v%2:proof='exact L11'
        if r==3 and fact and 'L21' in m['public']:proof='exact L21'
        return f'TIP\nTry reflexivity.\nNOTE\nStep {r}.\nFACT\n{goal}\nJUSTIFY\n{proof}\nPROOF\n'+('rfl' if win else 'exact False.elim')
    def send(self,req):
        f=Future()
        self.count+=1;ident=req['identity'];m=ident['meta']
        self.sent.append(ident['key'])
        j=self.count
        if j in self.triggers:self.triggers[j]()
        k=int(H('latency',ident['key'])[:6],16)
        sec=(7+((k%23) if not self.reverse else 22-k%23)/5) if m['kind']=='seat' else 1
        end=round(self.t+sec,6)
        tid=sha([ident['key'],self.offset,self.mode,self.seed])[:32]
        fault=self.faults.get(j)
        if fault=='thread':tid=self.prior_tid
        self.prior_tid=tid
        raw=jsonwire(tid,self.answer(m),k%1600+5,err='HTTP 429 Too Many Requests' if fault=='429' else None,
                     fields=fault!='usage',reconnect=fault=='reconnect')
        if fault=='invalid':raw+=b'{\n'
        if fault=='tool':raw+=b'{"type":"item.started","item":{"type":"command_execution"}}\n'
        self.open[f]=(end,(raw,b'',429 if fault=='429' else 0,fault=='timeout',int(sec*1e9),end,self.t))
        self.max_active=max(self.max_active,len(self.open))
        return f
    def wait(self,fs,until):
        if any(f.done() for f in fs):return
        items=[t for f,(t,r) in self.open.items() if f in fs]+([until] if until is not None else [])
        require(items,'fixture wait deadlock')
        self.t=max(self.t,min(items))
        for f,(end,result) in list(self.open.items()):
            if self.t>=end:
                f.set_result(result)
                del self.open[f]
    def sample(self,rc):
        return dict(key=rc['key'],thread=rc['thread'],utc=iso(self.t),china=iso(self.t,CN),
            used_percent=round(self.pct+self.price*(self.count+self.offset),6),resets_at=self.reset,window_minutes=10080,short=[])
    def close(self):require(not self.open,'inflight not drained')

def fixture_store(root):
    s=Store(root,synthetic=True)
    for k in ('calls','quota','locks','state','rounds','frozen','audit','results','figures','config'):s.directory(k)
    return s
