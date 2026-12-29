from design import *
from verifier import Worker,seal
def run():
    t=time.monotonic()
    with Worker() as w:
        out={}
        for p,q in QS.items():
            a=w.static(q);out[p]=dict(actual=a,expected=q['type_hash'],decl=q['decl_sha'])
            if a.get('type_hash')!=q['type_hash']:print('bad',p,a,q['type_hash'])
        q=seal(dict(binders='(n : ℕ)',goal='n = n',opens='',args=['n']))
        f=w.verify(q,'rfl',{},('L11','n + 0 = n'))
        require(f['ok'],'positive fact')
        visible={'L11':dict(id='L11',decl_sha=q['decl_sha'],items=f['items'])}
        b=w.verify(q,'exact L11',visible)
        require(b['ok'] and b['semantic']==['L11'],'positive with dependency')
        negatives=['exact L11','sorry','admit','native_decide','exact DtrLemma11','exact True.intro','rfl\n#eval 0','rfl\naxiom foo : False','exact?; sorry']
        neg=[w.verify(q,v) for v in negatives]
        require(not any(v['ok'] for v in neg),'unsafe negative')
        require(not w.raw(dict(extra='',mode='verify',items=[dict(name='DtrGoal',binders='',goal='False',body='  sorry')]))['ok'],'kernel negative')
        put(AUDIT/'fixtures.json',dict(static=out,positive=[f,b],negative=neg,kernel_sorry_rejected=True,utc=utctime()))
        require(all(x['actual'].get('type_hash')==x['expected'] for x in out.values()),'static signatures')
    print('static 16/16, positive 2, negative 10, elapsed',round(time.monotonic()-t,2))
if __name__=='__main__':run()
