"""Gate 1 only. A request and response are a single charged sub-batch by default.
All four inputs are constructed before transmission. Replays do not reuse model completions.
"""
from team import *
from budget import Guard,LOG,STEP,MAX,SOFT
from verifier import Worker
import argparse,sys
D=ROOT/'data'
def selected():
    qs=read(D/'calibration.json')
    p=read(D/'gate1_plan.json')
    require(sha(p)==(D/'gate1_plan.sha256').read_text().strip() and p['pilot_sha']==fhash(D/'calibration.json') and p['reserve_sha']==fhash(D/'held_out.json'),'pool drift')
    require([q['id'] for q in qs]==p['order'],'queue drift')
    from pressure import activated
    extra=activated()
    if extra:
        qs.extend(extra)
        p['calibration'].update({q['id']:q['decl_sha'] for q in extra})
        p['order'].extend(q['id'] for q in extra)
    return qs,p
def dofirst():
    qs,plan=selected();q=qs[0]
    jobs=[fixed_request(q,1,i,blank(),[],[],plan['options'])[0] for i in range(1,5)]
    with Guard(1) as g:
        a=g.batch(q,'prefix',1,jobs)
    for rec in a:
        d=parse(rec['content'])
        print(rec['seat'],rec['model'],rec['usage'],rec['latency_s'],rec['finish'],{k:len(v) for k,v in d.items()})
def main():
    ap=argparse.ArgumentParser();ap.add_argument('action',choices=['first','calibrate','inspect'])
    ap.add_argument('--n',type=int,default=16);ap.add_argument('--width',type=int,default=1);ap.add_argument('--skip',type=int,default=0)
    a=ap.parse_args()
    if a.action=='first':
        dofirst();return
    qs,p=selected()
    if a.action=='calibrate':todo=[(q,'prefix') for q in qs[a.skip:a.n]]
    else:
        subset=read(D/'inspection.json')
        require(2<=len(subset)<=4,'subset')
        byid={q['id']:q for q in qs}
        todo=[(byid[i],arm) for i in subset[a.skip:a.n] for arm in sorted(p['arms'],key=lambda a:sha(['G1-arm-order',i,a]))]
    todo=[(q,arm) for q,arm in todo if not event_path(q,arm).exists()]
    if not todo:return
    if a.action=='inspect':
        require(read(LOG/'fixtures_exact.json')['ok'],'exact release check not certified')
    with Guard(a.width) as g, Worker(exact=a.action=='inspect') as w:
        for q,arm in todo:
            require(w.static(q).get('type_hash')==q['type_hash'],'static drift')
            print('starting',q['id'],arm,utctime(),flush=True)
            cfg=dict(p['options'],format=2) if q['id']!='M007' else p['options']
            run(q,arm,w,g,cfg)
if __name__=='__main__':main()
