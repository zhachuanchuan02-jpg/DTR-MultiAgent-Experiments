"""Deterministic synthetic fixtures. No model outputs and no study randomization."""
from pathlib import Path
import csv,itertools,sys,json,tempfile,random,hashlib,copy
import numpy as np
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'design'))
from allocate import lock_frame,verify,write_jobs,sha,canonical
from analyse import analyse,compare_paths,primary,load_data
from missing_bounds import bounds
from replan import size,workload,interaction
from make_plan import ensure

def rejected(f):
    try:f()
    except (ValueError,KeyError,FileExistsError):return
    raise AssertionError('should reject')
def table(p,rows):
    with p.open('w',newline='',encoding='utf8') as h:
        w=csv.DictWriter(h,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def run(t,phase,full):
    elig,raw,lock,execs,out=[t/a for a in ('eligible.txt','frozen.csv','lock.json','jobs.jsonl','result.csv')]
    n=13
    ids=[f'a{i:02}' for i in range(n)]
    elig.write_text('\n'.join(ids)+'\n')
    frame=[dict(family_id=k,snapshot_id=sha(k.encode()),bridge_eligible=int(phase=='P2' and j%2==1)) for j,k in enumerate(ids)]
    table(raw,frame)
    log=lock_frame(raw,phase,full,random.Random(195))
    lock.write_bytes(canonical(log));write_jobs(log,execs);rejected(lambda:write_jobs(log,execs))
    ass=verify(log)
    r=[]
    for i,line in enumerate(execs.read_text().splitlines()):
        row=json.loads(line);sid=row['snapshot_id'];fid=row['family_id']
        assert fid==ids[i] and row['jobs']==ass[fid]['jobs']
        for job in row['jobs']:
            code=''.join(str(int((i+2*j+((job['mask']>>j)&1)+job['block'])%7==1)) for j in range(4))
            r.append(dict(cell='synthetic',family_id=fid,snapshot_id=sid,job_id=job['id'],
                         mode=job['mode'],block=job['block'],g=job['g'],mask=job['mask'],slot_hits=code,status='ok'))
    table(out,r)
    res=analyse(out,elig,phase,full,lock)
    assert res['assignment']['engine']=='fixture-only'
    for q in res['composition_diagnostic'].values():
        for name in ('net_change','share_of_slots_changed','gain','loss','rescue_vs_union'):
            assert q[name]==0.,(name,q)
    tampered=copy.deepcopy(log);tampered['body']['members'][0]['draw']['order'].pop()
    rejected(lambda:verify(tampered))
    tampered['sha256']=sha(canonical(tampered['body']));rejected(lambda:verify(tampered))
    tampered=copy.deepcopy(log);tampered['body']['members'][0]['draw']['masks'][0][1]=3
    tampered['sha256']=sha(canonical(tampered['body']));rejected(lambda:verify(tampered))
    table(out,r[1:]);rejected(lambda:load_data(out,elig,phase,full,lock))
    if phase=='P1':
        assert len(res['pilot_planning_gamma_sd'])==6
        if full:assert all(q==0 for q in res['pilot_planning_gamma_sd'].values())
        return
    assert res["verified_transfer"]["n"]==6 and res["verified_transfer"]["adjacent_shifts"]==[0]*4
    assert res["initial_length_control"]["ordinary_minus_length_matched"]==[0]*5
    table(out,r)
    d=bounds(out,elig,lock,full)
    assert d['least_favorable']==d['most_favorable'] and d['least_favorable']['holm']==res['main']['holm']
    x=load_data(out,elig,phase,full,lock)[1]
    pos=[(0,0),(0,1),(1,3),(2,4)]
    for i,k in pos:
        m=ass[ids[i]]['draw']['masks'][0][k]
        record=next(a for a in r if a['family_id']==ids[i] and a['job_id']==f'on.0.{m}')
        record.update(status='missing',slot_hits='')
    table(out,r);d=bounds(out,elig,lock,full)
    assert d['unresolved_jobs']==4 and d['complete_main_blocks']['n']==10
    for bits in itertools.product((0,1),repeat=4):
        for (i,k),v in zip(pos,bits):x[i,k]=v
        h=primary(x)
        for k in (1,2,3):
            assert d['least_favorable']['holm'][k]>=h['holm'][k]>=d['most_favorable']['holm'][k]
            for e in (0,4):
                label=f'{k}-{e}'
                assert d['least_favorable']['delta'][label]<=h['directed_differences'][label]['risk_diff']<=d['most_favorable']['delta'][label]
    rejected(lambda:load_data(out,elig,phase,full,lock))
    table(out,r[1:]);rejected(lambda:bounds(out,elig,lock,full))
def numeric():
    with (root/'checks/numeric/power.csv').open() as h:
        for row in csv.DictReader(h):
            v=size(float(row['discordance']),float(row['risk_difference']))
            assert v['first_90']['n']==int(row['n_grid_step_10'])
            assert abs(v['reference']['joint_lower']-float(row['both_lower_600']))<1e-6
    assert [interaction(x)['approx_n'] for x in (.4,.6,.8)]==[385,865,1537]
    assert size(1.)['candidate']['n']>=600
    assert workload(600,1200)['calls_including_screen']==108000
    assert workload(600,1200,True)['calls_including_screen']==129600
    rejected(lambda:size(.05,.1))
    z={'on.0.0':(1,0,0,0),'on.0.15':(0,1,0,0),'on.0.5':(0,0,1,0)}
    r=compare_paths(z,0,5);assert r[0]==r[7]==0 and r[3]==r[4]==1
if __name__=='__main__':
    ensure(__debug__,'No Python -O in checks')
    for p in ['P1','P2']:
        for f in [False,True]:
            with tempfile.TemporaryDirectory() as d:run(Path(d),p,f)
    print('PASS: saved randomized schedules, 4 synthetic P1/P2 layouts, bridge anchors and tamper detection')
    print('PASS: projection diagnostics, 32 completions of missing synthetic jobs with Holm and paired differences')
    numeric()
    print('PASS: nontrivial diagnostic example, 12 power scenarios, budgets and boundary checks')

