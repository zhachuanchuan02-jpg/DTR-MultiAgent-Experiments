from common import *
from collections import Counter
import csv,random
M=V3/'main_step5'
C=M/'recovery_22482/candidate_rebuilt'
PINS={
'STAGE3_PRIOR_PLAN.md':'f84700b947fe9549167a5c88068da50cdf452bc77257116002f1564374432285',
'main_step5/option_b/SHA256SUMS':'8445dc5cdb62d0066c1643180f91f8dc770a49e593f6315e0b96c1f434378b13',
'main_step5/control/DECISIONS.md':'d33fff505a664b22bb0d469a2c0a0b4d3256327d054b515959a6bfa8fd5aa3a6',
'main_step5/recovery_22482/candidate_rebuilt/policy.json':'dc80c185a258892940d7ce9daff555fd95ad8a65e73929c90e696bad09eb31d2',
'main_step5/recovery_22482/candidate_rebuilt/prior.json':'d7c36006046fa4a687097f93b7c7ea6a05bc5c8b504ce2f767f485071a8e00d8',
'main_step5/DISPATCH_STOPPED':'2fa541e133c92ce57f8116c122cb55d45751e2a58dce2d4366d4e2cc7fcf674a',
'SHA256SUMS':'1bf94784b5b01cdef3f8ba139cb27bbb956b1d8619b8af658ef16e4092d525ad',
'pool/lock.json':'53a7fe1bc9bf81d9a2dad4cd4e11f2d4dc3c0b91fed0858062fad690c58fb8c2',
'pool/manifest.csv':'aaac39aa8b451a0d92450cb1c0863558792e24af0b9cc6d45b6dde2b06eaa571',
'pool/stage3_heldout.jsonl':'58097c28c6c9277394d8b5763ca095835c8f667c6cd4489b6a207f5de6971f81',
'solver/stage3_heldout.jsonl':'09a7952e779ae686c32922b697b266607536380773590f7876911ac6d1c303d7'}
def inputs():
    for f,h in PINS.items():require(fhash(V3/f)==h,'changed pinned file '+f)
    lines=(M/'option_b/SHA256SUMS').read_text().splitlines()
    require(len(lines)==44,'Option B index')
    for line in lines:
        h,name=line.split('  ',1)
        require(fhash(M/name)==h,'Option B release mismatch')
    for name in ['policy.json','prior.json']:require(fhash(DATA/name)==fhash(C/name),'policy lock')
    root_index={x[66:]:x[:64] for x in (V3/'SHA256SUMS').read_text().splitlines()}
    for k,v in PINS.items():
        if k.startswith(('pool/','solver/')):require(root_index[k]==v,'pool pin')
    prior=read(DATA/'prior.json')
    require(prior['learner']==fhash(DATA/'policy.json') and prior['method']==fhash(M/'control/DECISIONS.md'),'control binding')
    require(prior['choices']==list(ARMS) and len(prior['positions'])==80,'positions')
    for i,z in enumerate(prior['positions'],1):require(z['position']==i and set(z['order'])==set(ARMS) and len(z['order'])==6 and len(set(z['draw']))==2 and set(z['draw'])<=set(S),'invalid action')
def params(s):
    depth=0;args=[]
    for j,x in enumerate(s):
        if x in '({':
            if depth==0:args+=s[j+1:].split(':',1)[0].split()
            depth+=1
        elif x in ')}':depth-=1
        elif not depth:require(x.isspace(),'unexpected parameter')
    require(not depth and len(set(args))==len(args) and all(re.fullmatch(r"[\w'₀-₉]+",n) and n!='_' for n in args),'binder parser')
    return args
def questions():
    lock=read(V3/'pool/lock.json')
    cat=rows(V3/'pool/stage3_heldout.jsonl');bare=rows(V3/'solver/stage3_heldout.jsonl')
    with (V3/'pool/manifest.csv').open() as f: manifest=[r for r in csv.DictReader(f) if r['split']=='stage3_heldout']
    require(len(cat)==len(bare)==len(manifest)==80 and [m['id'] for m in cat]==lock['group_ids']['stage3_heldout'],'order')
    out={};roles={};counts=Counter()
    for i,(m,t,u) in enumerate(zip(cat,bare,manifest),1):
        p=f'H{i:03d}';dom=m['domain']
        require(i==m['position']==int(u['position']) and m['split']=='stage3_heldout' and all(m[k]==u[k] for k in ('id','decl_sha','type_hash','bare_sha256','domain')),'manifest')
        require(set(t)=={'binders','opens','goal'} and all(m[k]==v for k,v in t.items()) and sha(t)==m['bare_sha256'],'non-declaration input')
        require(sha(f"theorem DtrGoal {t['binders']} : {t['goal']} := by")==m['decl_sha'],'declaration')
        j=counts[dom];counts[dom]+=1
        if j%4==0:
            g=random.Random(int(sha(['stage3-role-v1',dom,j]),16))
            a=g.sample(S,4);roles[dom]=[a[b:]+a[:b] for b in g.sample(range(4),4)]
        out[p]=dict(t,id=p,source_id=m['id'],domain=dom,args=params(t['binders']),decl_sha=m['decl_sha'],type_hash=m['type_hash'],assignment={'roles':roles[dom][j%4]})
    require(counts==Counter(alg=20,num=20,dis=20,fun=20),'domains')
    for k in ('decl_sha','type_hash','source_id'):require(len({q[k] for q in out.values()})==80,'duplicates')
    return out
def plan(qs):
    return dict(version=1,inputs=PINS,options=OPTIONS,arms=list(ARMS),prefix=[1,2],suffix=[3,4,5],warning=800,hard=900,threads=3,base_reserve='0.105',communication='on',
      allocation='prefix unsolved in locked order, positions 1..n',questions_sha=sha(qs),ordered=[dict(p=p,decl=q['decl_sha'],type=q['type_hash'],roles=q['assignment']['roles'],
      seeds=[[int(sha(['DTR-V3-stage3-common-v1',q['decl_sha'],r,i])[:7],16) for i in S]for r in range(1,6)])for p,q in qs.items()])
def validate():
    inputs();qs=questions()
    require(read(DATA/'questions.json')==qs and read(DATA/'plan.json')==plan(qs),'design drift')
    return qs
if __name__=='__main__':
    inputs();q=questions()
    put(DATA/'questions.json',q,locked=True);put(DATA/'plan.json',plan(q),locked=True)
    print('Validated',len(validate()),'targets, 44 Option B pins; plan',fhash(DATA/'plan.json'))
