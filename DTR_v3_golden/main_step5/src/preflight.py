"""No credentials or network. Synthetic fixtures only, plus approved static statements."""
from protocol import *
from verifier import Worker,seal
from collections import Counter
import itertools,subprocess
def test():
    cases=[('PROOF\n:= by\n  rfl','rfl'),('PROOF: := by rfl','rfl'),('PROOF\nby rfl','rfl'),('PROOF\nby\n    rfl','rfl'),('PROOF\n:=by\n  exact True.intro','exact True.intro'),('PROOF\n:= byevil',' := byevil'.strip()),('PROOF\nrfl\nPROOF\n',''),('PROOF\nrfl\nPROOF\n:= by\n  exact False.elim','exact False.elim'),('PROOF\nhave h := by trivial\nexact h','have h := by trivial\nexact h'),('PROOF\n:= by := by rfl',':= by rfl'),('**PROOF**： := by\r\n  rfl','rfl'),('PROOF\nrfl','rfl'),('NOTE\n:= by rfl',''),('PROOF\n:= by','')]
    for j,(s,t) in enumerate(cases):require(parse(s)['proof']==t,'parser case '+str(j))
    require(len(QS)==320 and len(SLOTS)==150,'design')
    for d in DOM:
        for i in range(4):require(Counter(q['assignment']['roles'][i] for q in QS.values() if q['domain']==d)=={k:20 for k in SEATS},'roles')
    for n in range(18,151):
        for order in (range(1,n+1),repeats(n)):
            c=Counter(tuple(SLOTS[j-1]['half']) for j in order)
            require(max(c.values())-min(c.values())<=1 and len(c)==6,'mask')
        require(len(repeats(n))==18,'repeat count')
    for s in SLOTS:
        require(sorted(s['mask_order'])==list(SEATS) and set(s['main'])==set(ARMS)==set(map(branch,s['repeat'])),'bad slot')
        for i in range(5):require(resets('on'+str(i),s)==resets('rep_off'+str(i),s),'mask drift')
    ls=ROOT/'lean_env/runlean'
    version=subprocess.check_output([ls,'--version'],text=True,env={'PATH':'/bin:/usr/bin'}).strip()
    require('4.33.1' in version,'version')
    with Worker() as w:
        q=seal(dict(binders='(n : ℕ)',goal='n = n',opens='',args=['n']))
        ok=[]
        for code in ['rfl','by rfl',':= by\n  rfl',':= by\n  have hx : n = n := by rfl\n  exact hx']:
            v=w.verify(q,parse('PROOF\n'+code)['proof']);require(v['ok'],'positive');ok.append(v)
        f=w.verify(q,'simp',{},('L11','n + 0 = n'));require(f['ok'],'lemma')
        v=w.verify(q,'exact L11',{'L11':dict(id='L11',decl_sha=q['decl_sha'],items=f['items'])})
        require(v['ok'] and v['semantic']==['L11'],'dependency');ok.extend([f,v])
        neg=[]
        for src in ['exact L11',':= by sorry',':= by\n  admit','by native_decide','exact DtrLemma11','exact True.intro','rfl\n#eval 0','rfl\naxiom x : False','rfl\nPROOF\n','rfl\nPROOF\n:= by exact False.elim',':= by := by rfl','byevil']:
            v=w.verify(q,parse('PROOF\n'+src)['proof']);require(not v['ok'],'negative');neg.append(v)
        for st in ['sorry','admit']:
            v=w.raw(dict(extra='',mode='verify',items=[dict(name='DtrGoal',binders='',goal='False',body='  '+st)]))
            require(not v['ok'],'kernel placeholder');neg.append(v)
        print('parser and fixtures',len(cases),len(ok),len(neg),flush=True)
        checks={}
        for p,q in QS.items():
            a=w.static(q)
            require(a.get('ok') and a['type_hash']==q['type_hash'],'static '+p)
            checks[p]={'type_hash':a['type_hash'],'decl_sha':q['decl_sha']}
    put(EV/'offline_tests.json',dict(version=version,parser_cases=len(cases),positives=ok,negatives=neg,static=checks,utc=utctime()),locked=True)
    print('static',len(checks),'all passed')
if __name__=='__main__':test()
