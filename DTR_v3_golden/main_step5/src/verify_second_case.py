from common import *
import certificates,subprocess
from check_matchers import case,inline
from verifier import prepare
from replay import parse
def check():
    p='M099';a='rep_on0';q=read(DATA/'plan.json')['body']['questions'][p]
    x=read(folder(p,a)/'4.json')['body']['priv'][0]
    doc=json.loads(dbopen().execute("select answer from seats where p=? and arm=? and r=5 and i=1 and status='ok'",(p,a)).fetchone()[0])
    j=prepare(q,parse(doc['content'])['proof'],x['own'])
    trials=[case(q,j,'normal'),case(q,inline(j),'clean'),case(q,inline(j),'negative')]
    trials[-1]['spec']='False'
    for t in trials:t['tag']=t['tag'].replace('M118','M099')
    inp=[certificates.with_header(t,{p:q}) for t in trials]
    cmd=subprocess.run([ROOT/'lean_env/runlean','--run','CertifyNamed.lean'],input=''.join(canonical(x)+'\n' for x in inp),capture_output=True,text=True,timeout=2500)
    y=[json.loads(t) for t in cmd.stdout.splitlines()]
    require(cmd.returncode==0 and [x['ok'] for x in y]==[True,True,False],'second case')
    hs=[t['reports'][-1]['type_hash'] for t in y[:2]]
    require(hs[0]!=hs[1] and hs[1]==q['type_hash'],'wrong type')
    put(EV/'matcher_second.json',dict(utc=utctime(),case=p,expected=q['type_hash'],raw=hs[0],decl=q['decl_sha'],inputs=sha(inp),results=y),locked=True)
    print('M099 fresh checks passed, hash in context and independently',hs)
if __name__=='__main__':check()
