"""Synthetic unit fixtures only; never infer empirical results from these tests."""
from pathlib import Path
import sys,csv,tempfile,json
import numpy as np
from jsonschema import Draft202012Validator as Validator
from referencing import Registry, Resource
from scipy.stats import binomtest
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'design'))
from make_plan import plan,mask_for,seed,aggregate,recompose,SUBSETS,ensure
from analyse import holm,pval,primary,analyse,load_data
def wrong(f):
    try:f()
    except (ValueError,KeyError):return
    raise AssertionError('expected a rejected input')
def check_jobs():
    rows=list(csv.DictReader((root/'design/candidate_frame.csv').open()))
    assert len(set(r['source_id'] for r in rows))==244 and len(set(r['goal_text_hash'] for r in rows))==244
    assert [sum(r['phase']==p for r in rows) for p in ('P0','P1','hold')]==[12,96,136]
    assert plan('EXAMPLE-ONLY','P1')==json.loads((root/'design/example_jobs.json').read_text())
    forms={('tiny',0,0):8,('P0',0,0):25,('P1',0,0):18,('P1',1,0):29,('P2',0,0):12,('P2',0,1):17}
    for (ph,dense,bridge),n in forms.items():
        x=plan('snapshot',ph,dense,bridge)
        assert len(x)==n
        assert len({(i['order'],i['id']) for i in x})==n
        for r in x:
            assert sum(1<<a for a in r['reset_seats'])==r['mask']
            assert len(r['seeds'])==3 and all(len(row)==4 for row in r['seeds'])
            assert r['seeds'][1][2]==seed('snapshot',r['block'],2,2)
        if ph=='P0':
            slots={r['id']:r for r in x}
            assert slots['inplace']['mask']==slots['validate.off.2']['mask']
            assert slots['inplace']['seeds']==slots['on.0.0']['seeds']!=slots['resample']['seeds']
        if ph=='P2':
            assert len(plan('snapshot',ph,dense,bridge,True))==n+3
    assert [len(SUBSETS[k]) for k in range(5)]==[1,4,6,4,1]
    assert max(aggregate(recompose([0]*4,[0]*4)))==0
    wrong(lambda:recompose([0,1,0],[0]*4))
    print('PASS: candidate hashes, assignments, RNG coupling, job counts and masks')
def check_stats():
    for m in [0,1,2,6,14,47]:
        for w in range(m+1):
            exp=binomtest(w,m,p=.5,alternative='greater').pvalue if m else 1.
            assert abs(pval(w,m-w)-exp)<1.e-12
    assert holm({'a':.04,'b':.01,'c':.03})=={'b':.03,'c':.06,'a':.06}
    n=200
    f=lambda vals: np.array([[i<c for c in vals] for i in range(n)],int)
    x=primary(f([0,50,100,50,0]))
    assert x['strict_peak']==[2] and set(x['H3_doses'])=={1,2,3}
    y=primary(f([0,50,100,100,0]));assert y['H3_doses'] and not y['strict_peak']
    z=primary(f([0,50,100,150,200]));assert z['strictly_increasing'] and not z['H3_doses']
    z=primary(f([0,0,0,0,0]));assert not z['strict_peak'] and z['plausible_best']==list(range(5))
    ensure(primary(f([50,0,10,5,30]))['H3_doses']==[],'wrong superiority')
    wrong(lambda:primary(np.ones((5,5))*.5))
    print('PASS: exact one-sided tails, Holm, interior, plateau, monotone, tied and non-binary fixtures')
def fixtures():
    with tempfile.TemporaryDirectory() as folder:
        p=Path(folder)/'x.csv';e=Path(folder)/'eligible.txt'
        ids=['f'+str(t) for t in range(12)];e.write_text('\n'.join(ids)+'\n')
        for ph in ['P1','P2']:
            for full in [False,True]:
                rows=[]
                for j,key in enumerate(ids):
                    sid='UNOBSERVED-FIXTURE-'+key
                    for b in plan(sid,ph,dense=ph=='P1' and j<8,bridge=ph=='P2' and j<3,full_off=full):
                        mask=b['mask']
                        hit=''.join(str(int(((j+i*2+((mask>>i)&1))%9)==1)) for i in range(4))
                        rows.append(dict(cell='fixture',family_id=key,snapshot_id=sid,job_id=b['id'],mode=b['mode'],
                                         block=b['block'],g=b['g'],mask=mask,slot_hits=hit,status='ok'))
                def write(data):
                    with p.open('w',newline='') as h:
                        w=csv.DictWriter(h,fieldnames=list(rows[0]));w.writeheader();w.writerows(data)
                write(rows);res=analyse(p,e,ph,full)
                assert (ph=='P2')==('main' in res)
                assert res['description']['n']==12
                if ph=='P2': assert all(u['rescue']==0 for u in res['path_diagnostic'].values())
                if full:assert res['description']['on']==res['description']['off']
                json.dumps(res,sort_keys=True,allow_nan=False)
                for invalid in [rows[:-1],rows+[rows[-1]],[dict(rows[0],status='missing')]+rows[1:],
                                [dict(rows[0],mask=17)]+rows[1:],
                                [dict(rows[0],slot_hits='bad')]+rows[1:], [r for r in rows if r['family_id']!='f0']]:
                    write(invalid);wrong(lambda:load_data(p,e,ph,full))
    print('PASS: 4 synthetic pipelines incl. sampled, dense and non-recomposed arms; 24 invalid tables rejected')
def schemas():
    a,b=[json.loads((root/'design'/(n+'.schema.json')).read_text()) for n in ['response','event']]
    Validator.check_schema(a); Validator.check_schema(b)
    good=dict(kind='proof',claim='',body='by rfl',deps=[],route='rewrite',anchor='equality',note='',share='',publish=False)
    ok=Validator(a).is_valid
    assert ok(good) and not ok(dict(good,claim='altered')) and not ok(dict(good,publish=True))
    assert ok(dict(good,kind='lemma',claim='1 = 1',publish=True)) and not ok(dict(good,kind='pass'))
    t='0'*64
    sample={}
    for k,d in b['properties'].items():
        if 'enum' in d:sample[k]=d['enum'][0]
        elif d.get('type')=='string':sample[k]=t
        elif d.get('type') in ('number','integer'):sample[k]=d.get('minimum',0)
        elif d.get('type')=='boolean':sample[k]=False
        elif d.get('type')=='array':sample[k]=[]
        else:sample[k]=None
    sample.update(action=good,at_utc='2026-12-14T00:00:00Z')
    reg=Registry().with_resource('response.schema.json',Resource.from_contents(a))
    schema=Validator(b,registry=reg)
    schema.validate(sample)
    assert not schema.is_valid(dict(sample,mask=16)) and not schema.is_valid(dict(sample,input_tokens=4097))
    assert not schema.is_valid(dict(sample,action=dict(good,publish=True)))
    print('PASS: two JSON Schema documents, nested references, positive and negative cases')
if __name__=='__main__':
    ensure(__debug__,'Do not use optimized Python for checks')
    check_jobs();check_stats();fixtures();schemas()
