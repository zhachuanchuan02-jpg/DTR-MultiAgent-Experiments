"""Check Lean's auxiliary matcher identity when a theorem uses an earlier verified fact."""
from common import *
from replay import parse
from verifier import prepare,Worker
def examples():
    q=read(DATA/'plan.json')['body']['questions']['M118']
    past=read(folder('M118','on2')/'3.json')['body']
    visible={k:v for t in past['board'] for k,v in t['facts'].items()}
    z=dbopen();cases=[]
    for seat in (2,4):
        y=z.execute("select answer from seats where p='M118' and arm='on2' and r=4 and i=? and status='ok'",(seat,)).fetchone()
        v=parse(json.loads(y[0])['content'])
        cases.append(prepare(q,v['proof'],visible))
    return q,cases
if __name__=='__main__':
    q,cases=examples()
    with Worker() as worker:
        print('clean goal',worker.static(q),flush=True)
        for g in cases:
            r=worker.raw(g)
            print('dependency prelude',r['ok'],[(z['name'],z['type_hash']) for z in r.get('proofs',[])],flush=True)
            import textwrap
            v=g['items'][-1].copy()
            v['body']=''.join('  have '+x['name']+' '+x['binders']+' : '+x['goal']+' := by\n'+textwrap.indent(x['body'],'  ')+'\n' for x in g['items'][:-1])+v['body']
            t=worker.raw(dict(g,items=[v]))
            print('local proof',t['ok'],[(z['name'],z['type_hash']) for z in t.get('proofs',[])],t.get('error','')[:90])
    print(utctime())
