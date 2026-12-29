from common import *
import certificates,subprocess,textwrap
from matcher_diagnostic import examples
from replay import decl
from verifier import Worker
def inline(j):
    a=j['items'][-1].copy()
    a['body']=''.join('  have '+x['name']+' '+x['binders']+' : '+x['goal']+' := by\n'+textwrap.indent(x['body'],'  ')+'\n' for x in j['items'][:-1])+a['body']
    return dict(j,items=[a])
def case(q,j,tag):
    names=[t['name'] for t in j['items']]
    body=''.join(decl(q,t['name'],t['goal'])+'\n'+t['body']+'\n' for t in j['items'])
    spec='('+j['items'][-1]['goal']+')'
    return dict(names=names,scope='open scoped Real Nat Topology Polynomial BigOperators\n',tag='M118.'+tag,spec=spec,code=body)
def run():
    q,js=examples();ls=certificates.fixtures()
    for index,j in enumerate(js):
        ls.append(case(q,j,str(index)+'.prelude'))
        ls.append(case(q,inline(j),str(index)+'.local'))
        ls.append(case(q,dict(j,items=j['items'][:1]),str(index)+'.fact'))
    negative=case(q,inline(js[0]),'negative');negative['spec']='False';ls.append(negative)
    trials=[certificates.with_header(x,{'M118':q}) for x in ls]
    y=subprocess.run([ROOT/'lean_env/runlean','--run','CertifyNamed.lean'],input=''.join(canonical(x)+'\n' for x in trials),capture_output=True,text=True,timeout=650)
    require(y.returncode==0,'kernel command')
    result=[json.loads(s) for s in y.stdout.splitlines()]
    for r in result:print(r['tag'],r['ok'],(r.get('reports') or [{}])[-1].get('type_hash'),r.get('reason','')[:80])
    require([x['ok'] for x in result]==[True,False,False,False,False]+[True]*6+[False],'audit failed')
    require(all(result[i]['reports'][-1]['type_hash']==q['type_hash'] for i in [6,9]),'locked type')
    put(EV/'matcher_tests.json',dict(utc=utctime(),cases=result,inputs=sha(trials),code=fhash(ROOT/'lean_env/CertifyNamed.lean')),locked=True)
if __name__=='__main__':run()
