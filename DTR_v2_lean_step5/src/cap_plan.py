"""Only the three already fixed Gate 1 engineering states. Offline plan builder."""
from common import *
from pilot import selected
from team import fork,fixed_request,load_frozen
CAPS=('cap_low','cap_medium')
FILE=ROOT/'data/cap_plan.json'
def create():
    qs=selected()[0]
    chosen=read(ROOT/'data/inspection.json')
    trials={}
    for q in qs:
        i=q['id'];p=read(ROOT/'logs/runs'/i/'prefix.json')
        if i not in chosen:
            require(p['solved'],'inconsistent enrollment');continue
        require(not p['solved'],'unmatched prefix')
        priv,c0,h,cfg=fork(q,'on0')
        work=[fixed_request(q,4,j,priv[j-1],c0,[],cfg)[0] for j in range(1,5)]
        trials[i]=dict(frozen=h,decl=q['decl_sha'],base=[sha(w) for w in work],
                       truncated=sum(e['finish']=='length' for e in p['events']))
        for code in CAPS:
            effort=code.split('_')[1]
            trials[i][code]=[sha(dict(w,max_tokens=4096,reasoning_effort=effort)) for w in work]
    require(len(trials)==3 and sum(x['truncated'] for x in trials.values())>=18,'truncation trigger')
    planned=sorted([[i,a] for i in trials for a in CAPS],key=lambda x:sha(['G1-caps-only']+x))
    return dict(design='Gate1 single round 4, full inheritance only. No state updates or further rounds.',
                population='all 3 unsolved prefix questions; observed 21 of 36 length-limited at 2048',
                reason='measure length, full proof submission, Lean verdict, tokens, billed cost and latency',
                order=planned,trials=trials,max_extra_calls=24,cny_total_cap=35,
                ordinary_controls=['on0','off0','placebo'],end_at='before stage 2',start_spend_max=20)
def load():
    obj=read(FILE)
    require(sha(obj)==FILE.with_suffix('.sha256').read_text().strip() and obj==create(),'calibration plan changed')
    return obj
if __name__=='__main__':
    plan=create(); put(FILE,plan,locked=True)
    h=FILE.with_suffix('.sha256')
    if not h.exists():h.write_text(sha(plan)+'\n');h.chmod(0o400)
    print(utctime(),load()['order'],sha(plan))
