"""Randomize a frozen P1 or P2 roster once, or regenerate jobs from its saved assignment log.
No model calls. Input ordered CSV columns: family_id,snapshot_id,bridge_eligible (0 or 1).
The study runs draw masks and slot permutations from SystemRandom. The fixed prefix and
post-branch generation streams in make_plan.py remain paired. Do not redraw an actual trial.
"""
from pathlib import Path
import csv,json,hashlib,argparse,secrets,re
from make_plan import SUBSETS,ensure,plan
def sha(data):return hashlib.sha256(data).hexdigest()
def canonical(x):return json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(',',':')).encode()
def lock_frame(file,phase,full_off=False,rng=None):
    ensure(phase in ('P1','P2'),'only P1 and P2 are randomized here')
    real=rng is None
    if real:rng=secrets.SystemRandom()
    with Path(file).open(encoding='utf-8-sig',newline='') as f:
        reader=csv.DictReader(f)
        ensure(reader.fieldnames==['family_id','snapshot_id','bridge_eligible'],'wrong header')
        data=list(reader)
    ensure(len(data)>0,'empty frozen frame')
    members=[];prior=0
    for j,r in enumerate(data):
        ensure(len(r)==3 and r['bridge_eligible'] in ('0','1'),'incomplete bridge label')
        flag=int(r['bridge_eligible'])
        ensure(phase=='P2' or flag==0,'P1 bridge label must be 0')
        draw={'masks':[[rng.choice(SUBSETS[k]) for k in range(5)] for b in range(2 if phase=='P1' else 1)]}
        bridge=bool(flag and prior<120)
        jobs=plan(r['snapshot_id'],phase,phase=='P1' and j<8,bridge,full_off,draw)
        draw['order']=[x['id'] for x in jobs];rng.shuffle(draw['order'])
        prior+=flag
        members.append(dict(**r,draw=draw))
    body=dict(version=1,phase=phase,full_off=bool(full_off),members=members,
              engine='SystemRandom' if real else 'fixture-only',
              frozen_csv_sha256=sha(Path(file).read_bytes()))
    lock=dict(body=body,sha256=sha(canonical(body)))
    verify(lock)
    return lock
def verify(lock):
    b=lock['body']
    ensure(sha(canonical(b))==lock['sha256'],'changed allocation file')
    ensure(b['version']==1 and b['phase'] in ('P1','P2') and type(b['full_off']) is bool,'bad design')
    ensure(b['engine'] in ('SystemRandom','fixture-only'),'bad random source')
    assignment={};seen=set();prior=0
    for j,item in enumerate(b['members']):
        fid,sid,d=item['family_id'],item['snapshot_id'],item['draw']
        ensure(isinstance(fid,str) and fid==fid.strip() and fid and not any(x in fid for x in '\n\r') and fid not in assignment,'invalid family')
        ensure(re.fullmatch('[0-9a-f]{64}',sid) and sid not in seen,'invalid snapshot')
        seen.add(sid)
        phase=b['phase'];flag=item['bridge_eligible']
        ensure(flag in (('0','1') if phase=='P2' else ('0',)),'wrong bridge scope')
        bridge=flag=='1' and prior<120;prior+=int(flag)
        ensure(len(d['masks'])==(2 if phase=='P1' else 1) and isinstance(d['order'],list),'wrong blocks')
        for m in d['masks']:
            ensure(len(m)==5 and all(type(x) is int and x in SUBSETS[k] for k,x in enumerate(m)),'invalid anchor')
        jobs=plan(sid,phase,phase=='P1' and j<8,bridge,b['full_off'],d)
        assignment[fid]=dict(snapshot_id=sid,draw=d,jobs=jobs)
    ensure(len(assignment)>0,'empty allocation')
    return assignment
def read_lock(path,ids,phase,full_off):
    lock=json.loads(Path(path).read_text(encoding='utf-8'))
    assignment=verify(lock)
    ensure(phase==lock['body']['phase'] and full_off==lock['body']['full_off'],'allocation mode')
    ensure(list(assignment)==ids,'eligible order is different from the frozen allocation')
    return assignment,lock['body']['engine'],lock['sha256']
def write_jobs(lock,filename):
    rows=verify(lock)
    with Path(filename).open('x',encoding='utf8') as f:
        for j,(family,entry) in enumerate(rows.items()):
            f.write(canonical(dict(family_id=family,snapshot_id=entry['snapshot_id'],jobs=entry['jobs'])).decode()+'\n')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    p=parser.add_subparsers(dest='verb',required=True)
    a=p.add_parser('draw');a.add_argument('frame');a.add_argument('lock')
    a.add_argument('--phase',choices=['P1','P2'],required=True);a.add_argument('--full-off',action='store_true')
    a=p.add_parser('export');a.add_argument('lock');a.add_argument('jobs')
    v=parser.parse_args()
    if v.verb=='draw':
        ensure(not Path(v.lock).exists(),'existing lock file')
        lock=lock_frame(v.frame,v.phase,v.full_off)
        with Path(v.lock).open('x',encoding='utf-8') as f:f.write(json.dumps(lock,ensure_ascii=False,indent=2)+'\n')
        print('Save this digest independently before running any jobs:',lock['sha256'])
    else:
        lock=json.loads(Path(v.lock).read_text(encoding='utf8'));write_jobs(lock,v.jobs)
        print('Verified internal digest. Compare with the externally committed digest:',lock['sha256'])

