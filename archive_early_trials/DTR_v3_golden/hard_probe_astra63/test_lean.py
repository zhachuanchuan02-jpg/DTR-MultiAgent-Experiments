from certify import *
from design import QS
q=seal(dict(binders='(n : ℕ)',goal='n + 0 = n',args=['n'],opens=''))
print(check_version(),flush=True)
with Worker() as w:
    for p,v in QS.items():
        require(w.static(v).get('type_hash')==v['type_hash'],'type drift '+p)
    print('24/24 matching type hashes',flush=True)
    fact=w.verify(q,'rfl',{},('L11','n = n'))
    assert fact['ok'],fact
    vis={'L11':dict(id='L11',decl_sha=q['decl_sha'],items=fact['items'])}
    good=w.verify(q,'exact L11',vis)
    assert good['ok'] and good['direct']==['L11'],good
    for s in ['sorry','admit','exact L12','exact True.intro','rfl\naxiom bad : True','native_decide']:
        assert not w.verify(q,s)['ok'],s
    assert not w.verify(dict(q,goal='False'),'rfl')['ok']
    assert not w.raw(prepare(q,'rfl') | {'items':[dict(good['items'][-1],body='  sorry')]})['ok']
print('worker positive and negative fixtures passed',flush=True)
a=case('proof',q,good['items'])
b=case('lemma',q,fact['items'])
rows=certify([a,b,dict(a,tag='placeholder',code=a['code'].replace('(@DtrLemma11 n)','sorry')),
              dict(a,tag='drift',spec='False'),dict(a,tag='foreign',code='axiom Alien (n : ℕ) : n + 0 = n\ntheorem DtrGoal (n : ℕ) : n + 0 = n := Alien n\n',names=['DtrGoal']),
              dict(a,tag='leak',code='theorem DtrGoal (n : ℕ) : n + 0 = n := Alien n\n',names=['DtrGoal'])])
assert [r['ok'] for r in rows]==[True,True,False,False,False,False],rows
print('Independent Lean process:',[(r['tag'],r['ok']) for r in rows])
