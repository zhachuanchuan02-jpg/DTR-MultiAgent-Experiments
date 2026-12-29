"""Offline design only. Generate the v1 candidate manifest, post-fork jobs, and deterministic RNG keys.
Inputs are a pinned unmodified miniF2F Valid.lean or a short administrative snapshot id,
never an API key. No model, evaluator, shell or network execution.
"""
import argparse, csv, hashlib, itertools, json, re
from pathlib import Path
PIN='f0a20e14c1eeccd859d51bb4c2b3ee487889c303'
INPUT_SHA='57fd247dd3539ce91e6c9659d00490c5b473b4d1aafae53f46455c92419b8850'
ROOT='DTR-v1.0-20261214'
SUBSETS={k:tuple(m for m in range(16) if bin(m).count('1')==k) for k in range(5)}
def ensure(b,label):
    if not b:raise ValueError(label)
def digest(*keys):
    raw=json.dumps([ROOT,*keys],ensure_ascii=False,separators=(',',':')).encode('utf-8')
    return hashlib.sha256(raw).digest()
def index(n,*keys):
    # Rejection sampling avoids modulo bias for the finite subset lists.
    limit=(1<<256)//n*n
    for j in itertools.count():
        i=int.from_bytes(digest('draw',*keys,j),'big')
        if i<limit:return i%n
def mask_for(sid,block,k):
    return SUBSETS[k][index(len(SUBSETS[k]),sid,block,k)]
def seed(sid,block,round_no,seat,domain='post'):
    ensure(seat in range(4) and round_no in range(1,4),'invalid seat or round')
    return int.from_bytes(digest('seed',sid,domain,block,round_no,seat)[:4],'big') & 0x7fffffff
def plan(sid,phase='P1',dense=False,bridge=False,full_off=False,draws=None):
    """m bit i marks reset of seat i. P1 dense and P2 bridge eligibility fixed BEFORE outcomes."""
    jobs=[]
    def select(b,k):
        if draws is None:return mask_for(sid,b,k)
        m=draws['masks'][b][k]
        ensure(type(m) is int and m in SUBSETS[k],'invalid randomized subset')
        return m
    def add(tag,g,m,block=0,override=''):
        jobs.append(dict(id=tag,mode=override or 'normal',g=g,mask=m,k=bin(m).count('1'),block=block))
    for block in range(2 if phase=='P1' else 1):
        full=(phase=='P0' or (phase=='P1' and dense and not block))
        masks=range(16) if full else [select(block,k) for k in range(5)]
        for m in masks:add(f'on.{block}.{m}',1,m,block)
        offmask=masks if full_off and phase in ('P1','P2') else (0,15)
        for m in offmask:add(f'off.{block}.{m}',0,m,block)
    twin=select(0,2)
    if phase in ('P0','tiny'):
        for k in ([1,2,3] if phase=='P0' else [2]):
            add('validate.off.'+str(k),0,select(0,k))
        add('full_transfer',1,0,override='fresh_session_inherit_all')
        add('inplace',1,twin,override='old_session_clear_selected')
        if phase=='P0':
            add('resample',1,0,1)
            add('cold',1,15,override='wipe_old_board')
    elif phase=='P1':
        add('cold',1,15,override='wipe_old_board')
        add('length.2',1,twin,override='initial_length_control')
        add('selective.2',1,twin,override='remove_failed_attempts')
        add('compress',1,0,override='compress_all')
    elif phase=='P2':
        add('cold',1,15,override='wipe_old_board')
        for k in range(1,5):add('length.'+str(k),1,select(0,k),override='initial_length_control')
        if bridge:
            for k in range(5):add('bridge.'+str(k),1,select(0,k),override='verified_bridge')
    else:raise ValueError(phase)
    if phase=='tiny':
        jobs=[x for x in jobs if x['k'] in (0,2,4)]
    ensure(len(jobs)==len(set(x['id'] for x in jobs)),'job id collision')
    # Ties in treatment, not in job id, are intended in controls. The slot-specific RNG stays paired.
    if draws is not None and 'order' in draws:
        order=draws['order']
        ensure(sorted(order)==sorted(j['id'] for j in jobs),'invalid randomized slot order')
        jobs.sort(key=lambda x:order.index(x['id']))
    else:
        jobs.sort(key=lambda x:digest('order',sid,phase,x['id']))
    for j,x in enumerate(jobs):
        x.update(order=j+1,deal_id=f'{sid}/{phase}/{x["id"]}',
                 reset_seats=[i for i in range(4) if x['mask']>>i&1],
                 seeds=[[seed(sid,x['block'],r,i) for i in range(4)] for r in [1,2,3]])
    return jobs
def recompose(y0,y4):
    """Two length-four status vectors, same snapshot/block; success = any seat has a valid solution."""
    ensure(len(y0)==len(y4)==4 and all(v in (0,1) for v in [*y0,*y4]),'expected binary 4-vectors')
    return {m:int(any((y4 if (m>>i)&1 else y0)[i] for i in range(4))) for m in range(16)}
def aggregate(f):
    ensure(set(f)==set(range(16)),'all masks required')
    return [sum(f[m] for m in masks)/len(masks) for masks in SUBSETS.values()]
def frame(src):
    data=Path(src).read_bytes()
    ensure(hashlib.sha256(data).hexdigest()==INPUT_SHA,'unexpected Valid.lean revision')
    text=data.decode()
    # This grammar is checked only for this exact immutable file, not arbitrary Lean input.
    chunks=re.findall(r'(?ms)^theorem\s+(\S+)(.*?)\s*:=\s*by\s+sorry\b',text)
    ensure(len(chunks)==len(set(re.findall(r'^theorem\s+(\S+)',text,re.M)))==256,'unexpected declarations')
    retained=[(n,t) for n,t in chunks if '.variants.' not in n]
    ensure(len(retained)==len(set(n for n,_ in retained))==244,'unexpected root count')
    hashes=set()
    for rank,(name,t) in enumerate(sorted(retained,key=lambda x:digest('frame',x[0])),1):
        ensure('sorry' not in t and 'admit' not in t,'placeholder in goal')
        h=hashlib.sha256(re.sub(r'\s+','',t).encode()).hexdigest()
        ensure(h not in hashes,'exact duplicate goal modulo spaces');hashes.add(h)
        yield dict(rank=rank,phase='P0' if rank<=12 else 'P1' if rank<=108 else 'hold',
                   source_id=name,goal_text_hash=h,has_answer_tag=int('answer(' in t),
                   sha256=INPUT_SHA,revision=PIN,review_status='UNSCREENED')
def main():
    a=argparse.ArgumentParser()
    a.add_argument('--valid',type=Path);a.add_argument('--snapshot');a.add_argument('--out',type=Path,required=True)
    a.add_argument('--phase',choices=('tiny','P0','P1','P2'),default='P1')
    a.add_argument('--full-off',action='store_true')
    a.add_argument('--dense',action='store_true');a.add_argument('--bridge',action='store_true')
    v=a.parse_args()
    ensure(bool(v.valid)!=bool(v.snapshot),'supply exactly one of --valid or --snapshot')
    if v.valid:
        rows=list(frame(v.valid))
        with v.out.open('w',encoding='utf-8',newline='') as fh:
            w=csv.DictWriter(fh,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    else:
        v.out.write_text(json.dumps(plan(v.snapshot,v.phase,v.dense,v.bridge,v.full_off),indent=2)+'\n')
if __name__=='__main__':main()
