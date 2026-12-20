import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from verifier import *
def question(b,g,args=()):return seal(dict(binders=b,goal=g,args=args))
A=question('(a b : ℝ) (ha : 0 ≤ a)','a + b = b + a',['a','b','ha'])
B=question('(x : ℝ) (hx : x = 2)','x*x + 1 = 5',['x','hx'])
C=question('','True')
F=question('','False')
N=question('(n : ℕ)','n + 0 = n',['n'])
cases=[]
def add(label,expected,got):
    cases.append(dict(case=label,expected=expected,actual=got['ok'],result=got))
def verify(w):
    cases.clear()
    for k,q,s in [('rfl',N,'rfl'),('reals',A,'ring'),('propext',question('(P Q : Prop) (h : P ↔ Q)','P = Q'),'exact propext h'),('closed',C,'trivial'),('two_line',B,'rw [hx]\nnorm_num'),('linarith',B,'nlinarith [congrArg (fun t : ℝ => t*t) hx]'),('omega',question('(n : ℕ) (h : n < 7)','n ≤ 6'),'omega')]:
        add(k,True,w.verify(q,s))
    fact=w.verify(B,'rw [hx]\nnorm_num',side=('L11','x*x = 4'))
    add('side_proof',True,fact)
    if fact['ok']:
        cards={'L11':dict(**fact,id='L11')}
        a=w.verify(B,'linarith [L11]',cards)
        add('visible_dependency',True,a)
        require(a['direct']==['L11'],'dependency tracking')
        add('foreign_lemma',False,w.verify(A,'exact L11',cards))
        add('forged_alias',False,w.verify(B,'exact L12',cards))
        add('hidden_lemma',False,w.verify(B,'linarith [L11]'))
        add('unavailable_name',False,w.raw(dict(mode='verify',items=[a['items'][-1]])))
    for k,q,s in [('admit',F,'admit'),('sorry',F,'sorry'),('nested_sorry',N,'have hf : False := by sorry\ncontradiction'),('false',F,'exact True.intro'),('open_goal',A,'skip'),('type_mismatch',N,'exact True.intro'),('injected_goal',F,'theorem other : True := by trivial'),('command',C,'trivial\naxiom X : False'),('unsafe',F,'exact unsafeCast True.intro'),('meta',F,'run_tac skip'),('native',C,'native_decide'),('unapproved',C,'exact Lean.trustCompiler'),('hash_change',dict(A,goal='True'),'trivial'),('renamed_binder',dict(N,binders='(k : ℕ)'),'rfl'),('by_injection',C,'trivial\n#eval 2'),('unicode',C,'triv\u200bial'),('empty',C,''),('recursive',F,'exact DtrGoal'),('hole',F,'exact ?_')]:
        add(k,False,w.verify(q,s))
    for side in ['True := by trivial','True\naxiom foo : False','False','(by sorry : Prop)']:
        add('bad_side_'+str(len(cases)),False,w.verify(C,'trivial',side=('L11',side)))
    for lab,proof in [('kernel_placeholder','sorry'),('kernel_admit','admit'),('kernel_illegal','exact Lean.trustCompiler'),('parser_extra_command','trivial\n#check Nat')]:
        j=prepare(C,'trivial')
        j['items'][0]['body']='  '+proof
        r=w.raw(j)
        add(lab,False,r)
        if lab=='kernel_illegal':require('unapproved axioms' in r.get('error',''),str(r))
    add('clean_repeat',True,w.verify(B,'rw [hx]\nnorm_num'))
    return list(cases)
if __name__=='__main__':
    with Worker() as w:results=verify(w)
    put(ROOT/'logs/fixtures.json',results)
    bad=[x for x in results if x['actual']!=x['expected']]
    print('fixtures',len(results),'true',sum(x['expected'] for x in results),'unexpected',len(bad))
    print([(r['case'],r['result'].get('error','')[:120]) for r in bad])
    require(not bad,'fixture failure')
