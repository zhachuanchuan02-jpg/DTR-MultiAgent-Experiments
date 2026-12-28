from verifier import *
print(lean_version(),flush=True)
q=seal(dict(binders='(n : ℕ)',goal='n = n',args=['n'],opens=''))
with Worker() as w:
    assert w.verify(q,'rfl')['ok']
    assert not w.verify(q,'exact False.elim')['ok']
    assert not w.verify(q,'sorry')['ok']
    fact=w.verify(q,'rfl',side=('L31','n + 0 = n'))
    assert fact['ok'],fact
    visible={'L31':dict(fact,id='L31')}
    assert not w.verify(q,'exact L31')['ok']
    v=w.verify(q,'exact L31',visible)
    assert v['ok'] and v['semantic']==['L31'],v
    print('PASS positive negative placeholder invisible kernel L31')
