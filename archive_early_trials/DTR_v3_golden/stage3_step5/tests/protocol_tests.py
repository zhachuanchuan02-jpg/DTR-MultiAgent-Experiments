"""No Lean or HTTP. Exercise two parsers and two replay paths on synthetic state."""
from pathlib import Path
import sys
def deny_online(event, args):
    if event.startswith('socket.') or event.startswith('subprocess.') or event in ('os.system','os.posix_spawn'):
        raise AssertionError('offline fixture only')
sys.addaudithook(deny_online)
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from unittest.mock import patch
from concurrent.futures import Future
import copy, json
from common import require, canonical, sha, ARMS, OPTIONS
import protocol as P, replay as R, verifier as V

def rejected(fn):
    try:fn()
    except ValueError:return
    raise AssertionError('invalid case unexpectedly accepted')

def run():
    cases=[('PROOF\n:= by\n  rfl','rfl'),('PROOF: := by rfl','rfl'),
           ('PROOF\nby rfl','rfl'),('PROOF\nby\n    rfl','rfl'),
           ('PROOF\n:=by\n  exact True.intro','exact True.intro'),
           ('PROOF\n:= byevil',':= byevil'),('PROOF\nrfl\nPROOF\n',''),
           ('PROOF\nrfl\nPROOF\n:= by\n  exact False.elim','exact False.elim'),
           ('PROOF\nhave h := by trivial\nexact h','have h := by trivial\nexact h'),
           ('PROOF\n:= by := by rfl',':= by rfl'),('**PROOF**： := by\r\n  rfl','rfl'),
           ('PROOF\nrfl','rfl'),('NOTE\n:= by rfl',''),('PROOF\n:= by',''),
           ('TIP\nok\nPROOF\n   NONE',''),('   PROOF\n:=\n by\tomega','omega'),
           ('PROOF\n\x60\x60\x60lean\nby exact h\n\x60\x60\x60','exact h'),
           ('TIP\nNo more.\nPROOF: by exact h\nPROOF: N/A','')]
    require(P.template(OPTIONS)==R.SYSTEM and P.ROLES==R.ROLES,'template')
    for s,want in cases:
        require(P.parse(s)==R.parse(s) and P.parse(s)['proof']==want,'wrong parse')
    for s in ('by simp [foo] -- exact','T.exact ; calc\n  ring','  apply?; decide\n  assumption',
              'by_cases hx\n  simp_all at *','exact_mod_cast h -- apply','rwa [abc]','nlinarith\nsorry'):
        err='<input>:4:0: error: h0 : a + b ≥ 2\n  x'
        require(P.errsig(err,s)==R.error_key(err,s) and P.tactics(s)==R.routes(s),'tag drift')
    f=P.blank()
    f['own']['L11']=dict(share=False,goal='z ≥ t')
    for tip in ('Private note\nread','(private)','z >= t','NOTE: x','FACT\nFirst'):
        require(not P.public_tip(dict(tip=tip,lemma_goal='',shared=False),f)[0],'tip filter')
    require(P.public_tip(dict(tip='use induction',lemma_goal='',shared=False),f)==('use induction','ok'),'benign tip')
    card=P.new_card(2,'analyse '*800,None,None)
    require(P.count(P.card_text(card))<=448,'card token ceiling')
    q=V.seal(dict(id='T001',assignment={'roles':[3,4,2,1]},opens='',args=['n'],
        binders='(n : ℕ)',goal='n = n',type_hash='dummy',source_id='NOT_IN_PROMPT',domain='alg'))
    req=P.fixed_request(q,1,1,P.blank(),[],[])[0]
    require('NOT_IN_PROMPT' not in canonical(req),'metadata leak')
    rejected(lambda:P.fixed_request(dict(q,goal='False'),1,1,P.blank(),[],[]))
    rejected(lambda:P.fixed_request(q,1,1,P.blank(),[],[],dict(OPTIONS,temperature=1)))
    # Fake verification results, used only in process memory. Exercise dependency
    # expansion, fallback, disclosure filtering and both replay algorithms.
    class Sim:
        def verify(self,q,body,visible,side=None):
            if body=='fail':return dict(ok=False,error='<input>:4:3: error: synthetic fixture')
            work=V.prepare(q,body,visible,side)
            items=work['items'];proofs=[]
            for item in items:
                deps=[x['name'] for x in items if x['name'] in item['body']]
                proofs.append(dict(name=item['name'],type_hash='dummy',deps=deps,axioms=[],forallKernel=True))
            use=['L'+k[8:] for k in proofs[-1]['deps']]
            return dict(ok=True,proofs=proofs,decl_sha=q['decl_sha'],items=items,
                        source_sha=sha(V.source(work)),semantic=use,direct=use)
        def submit(self,job,*args):
            response=Future()
            response.set_result(P.solve_and_card(self,*args))
            return response
    pool=Sim();record={};attempts=[];dispatched=[];roots=ROOT/'offline'/'synthetic_not_written'
    def put(path,data,*,locked=False):
        require(locked and (path not in record or record[path]==data),'committed state changed')
        record[path]=copy.deepcopy(data)
    def read(path):return copy.deepcopy(record[path])
    def dispatch(p,a,r,requests):
        out=[]
        for i,msg in enumerate(requests,1):
            text=msg['messages'][1]['content']
            require('NOT_IN_PROMPT' not in text,'metadata in wire')
            if r==2:require('L1'+str(i)+' : 0 ≤ n' in text,'own private missing')
            if r==3:
                require(('My private '+str(i)) in text if i not in mask[a] else 'My private' not in text,'reset leak')
                require('L21 : ' not in text or i==1 and i not in mask[a],'dependent lemma published')
            require(all('My private '+str(j) not in text for j in range(1,5) if j!=i),'cross-seat note')
            if r>3:
                for k in ARMS:
                    if k!=a:require(('unique-'+k+'!') not in text,'cross-arm leak')
            tip='unique-'+a+'!' if r>2 else 'Check L11' if r==1 else 'use algebra'
            fact='0 ≤ n' if r==1 else 'n ≥ 0'
            body='exact L11' if i==1 and r==2 else 'omega'
            proof='fail' if r<5 else 'exact rfl'
            content=f'TIP\n{tip}\nNOTE\nMy private {i}\nFACT\n{fact}\nJUSTIFY\n{body}\nPROOF\n:= by {proof}'
            response=dict(valid=True,http=200,model='step-5',finish='stop',content=content,
                          request_sha=sha(msg),local_input=sum(P.count(c['content']) for c in msg['messages']),
                          local_output=P.count(content))
            for j in range(1,3):
                y=response if j==2 else dict(valid=False,http=429,request_sha=sha(msg),local_input=response['local_input'],local_output=0)
                attempts.append(dict(id=len(attempts)+1,p=p,arm=a,r=r,i=i,attempt=j,
                                     request=canonical(msg),reqsha=sha(msg),answer=canonical(y),
                                     response_sha=sha(y),status='ok' if j==2 else 'failed'))
            out.append(response)
        dispatched.append((p,a,r))
        return out
    mask={k:x for k,x in zip(ARMS,[[],[1,2,3,4],[1,3],[2,4],[],[1]])}
    with patch.object(P,'put',put),patch.object(P,'read',read),patch.object(Path,'exists',lambda path:path in record):
        frozen,pref=P.play(q,'prefix',[],None,pool,dispatch,roots)
        docs={k:P.play(q,k,mask[k],frozen,pool,dispatch,roots)[1] for k in ARMS}
        for k in ARMS:
            require(P.play(q,k,mask[k],frozen,pool,dispatch,roots)==(None,docs[k]),'resume must reuse barriers')
        require(len(dispatched)==20,'unexpected dispatch count')
        rejected(lambda:P.play(q,'Keep',[1],frozen,pool,dispatch,roots))
        rejected(lambda:P.play(q,'Keep',[],dict(frozen,solved=True),pool,dispatch,roots))
    with patch.object(R,'read',read),patch.object(Path,'rglob',lambda d,g:[x for x in record if d in x.parents]):
        reader=R.Replay(roots,attempts)
        state,doc=reader.play(q,'prefix',[],None)
        require(state==frozen and doc==pref,'independent freeze')
        for k in ARMS:require(reader.play(q,k,mask[k],state)==(None,docs[k]),'independent replay')
        summary=reader.finish()
        require(summary['seats']==80 and summary['attempts']==160 and summary['accepted']==104,'replay coverage')
        for key,new in [('request','{}'),('response_sha','broken'),('status','ok'),('attempt',3)]:
            bad=copy.deepcopy(attempts);bad[0][key]=new
            rejected(lambda:R.Replay(roots,bad).play(q,'prefix',[],None))
        rejected(lambda:R.Replay(roots,attempts+[attempts[0]]))
        rejected(lambda:R.Replay(roots,attempts).play(q,'Keep',[],frozen))
    return dict(passed=True,dual_parse=len(cases),tag_cases=7,tip_blocks=5,
                synthetic_replay=summary,synthetic_only=True,network_calls=0,lean_workers=0)

if __name__=='__main__':
    result=run()
    (ROOT/'offline/protocol_tests.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print(canonical(result))
