#!/usr/bin/env python3
"""Stage 2 only. No defaults that buy seats."""
from common import *
from prepare import load_plan,verify_old
from plan import pool_rows,accrue,check_slots
from protocol import configure,request,blank,new_card
from verifier import LeanPool,lean_version
import signal

def parse_args(args):
    ap=Parser(description='DTR v4 B · offline dry-run or explicit independent host run',allow_abbrev=False)
    choice=ap.add_mutually_exclusive_group(required=True)
    choice.add_argument('--live',action='store_true')
    choice.add_argument('--dry-run',action='store_true')
    ap.add_argument('--mode',choices=tuple(LIMITS),required=True)
    ap.add_argument('--resume',action='store_true')
    window=ap.add_mutually_exclusive_group()
    window.add_argument('--require-new-window',action='store_true')
    window.add_argument('--old-window-prerun',action='store_true')
    for x in ('max-inflight','lean-workers','max-delta-pp','max-used-pct'):ap.add_argument('--'+x,type=int)
    if not args:
        ap.print_help()
        return
    opt=ap.parse_args(args)
    if opt.dry_run:
        require(len(args)==3 and '--dry-run' in args,'dry-run takes only --mode')
    else:
        require(opt.resume and (opt.require_new_window or opt.old_window_prerun)==(opt.mode=='wave2') and opt.max_inflight==16 and
            opt.lean_workers==4 and [opt.max_delta_pp,opt.max_used_pct]==(OLD_WAVE2 if opt.old_window_prerun else LIMITS[opt.mode]),
            'use exact pre-registered mode, workers and limits')
    return opt

def dry(plan,inputs,mode):
    from quota import assess
    qs=pool_rows(plan)
    configure(inputs['shield'])
    check_slots(plan['slots'])
    # Fixed, fabricated eligibility pattern, discarded after this call.
    mask={r['id']:r['domain_rank']<=(7 if r['domain']=='fun' else 8) for r in plan['index']}
    if 'expansion' in plan:
        # Deterministic synthetic analog of the 49/120 shortfall, followed by 23 failures.
        old={'alg':8,'num':12,'dis':16,'fun':13}
        mask={r['id']:old[r['domain']] < r['domain_rank'] <=30 for r in plan['index']}
    done={};n=0
    while True:
        group,assign,missing=accrue(plan['index'],plan['slots'],done)
        if not group:break
        done.update({q:mask[q] for q in group})
    require(len(done)==(143 if 'expansion' in plan else 103) and len(assign)==72 and not missing,'dry schedule')
    priv=[blank() for _ in SEATS]
    cards=[new_card(i,'',None,None) for i in SEATS]
    for q in qs.values():
        for i in SEATS:
            request(q,'prefix','prefix',1,i,priv,[],[],None,[],None,None)
            request(q,'prefix','prefix',2,i,priv,[],cards,None,[],None,None)
    if mode!='wave2':n+=8*len(done)
    for slot in plan['slots']:
        q=qs[assign[slot['slot']]]
        for block in ('primary','repeat'):
            if block not in slot['queues']:continue
            phase=2 if block=='repeat' else slot['wave']
            if mode!='all' and mode!=f'wave{phase}':continue
            for arm in slot['queues'][block]['arms']:
                for r in (3,4,5):
                    for i in SEATS:
                        _,m,_,_=request(q,block,arm,r,i,priv,cards,[] if r==3 else cards,'dry',
                            slot['masks'][int(arm[-1])],'dry',slot)
                        n+=1
                        require(len(m['new_peers'])==(3 if arm.startswith('on') and r>3 else 0),'dry peers')
    require(n==dict(wave1=4320+8*len(done),wave2=5760,all=10080+8*len(done))[mode],'dry seat totals')
    old=PREVIOUS_RESET
    fresh=mode!='wave1'
    example=dict(utc=iso(old+100 if fresh else old-86400),used_percent=1 if fresh else 17,
        resets_at=old+604800 if fresh else old,short=[])
    base,stop=assess(mode,example,[],n,True,old)
    require(not stop,'dry budget')
    require(assess(mode,{**example,'used_percent':example['used_percent']+LIMITS[mode][0]},
        [dict(mode=mode,sample=example)],n,False,old)[1],'dry limits')
    if mode=='wave2':
        early=dict(example,utc=iso(old-86400),resets_at=old,used_percent=72)
        history=[dict(mode=mode,sample=early)]
        require(not assess(mode,early,[],n,True,old,prerun=True)[1] and
                assess(mode,early,[],n,True,old)[1] and
                assess(mode,dict(early,utc=iso(old-85000),used_percent=98),history,n,False,old,prerun=True)[1]=='absolute weekly limit'
                and assess(mode,example,history,n,True,old)==(example,''),'split dry budget')
        print('SYNTHETIC old cap 98 · fresh +50/65 · startup rollover verified')
    print(f'SYNTHETIC dry-run {mode} · S={len(done)} · {n} formal opportunities · plan {plan_id(plan)} · 0 calls · 0 state changes')

def main():
    opt=parse_args(sys.argv[1:])
    if not opt:return
    if opt.dry_run:
        p,inputs=load_plan()
        dry(p,inputs,opt.mode)
        return
    from host_only import authorize,Host
    authorize(opt)
    from engine import Engine,completion
    s=Store()
    with s.lock():
        plan,inputs=load_plan(s)
        if 'expansion' in plan:
            from expand_stage2 import require_clearance
            require_clearance(s)
        require(verify_old()==plan['objects'],'§1 origin evidence drift')
        require(lean_version()==plan['lean'],'Lean version drift')
        qs=pool_rows(plan)
        if s.has(completion(s,opt.mode)):
            # No CLI or clean worker startup on a completed invocation.
            e=Engine(s,plan,inputs,qs,opt.mode,Host(opt),None,opt.old_window_prerun)
            e.run()
            print('Already complete. Evidence replayed. No requests.')
            return
        with LeanPool() as lean:
            e=Engine(s,plan,inputs,qs,opt.mode,Host(opt),lean,opt.old_window_prerun)
            for sig in (signal.SIGINT,signal.SIGTERM):signal.signal(sig,e.interrupt)
            e.run()
            print(opt.mode,'complete, committed',e.committed,'· proceed to independent audit')

if __name__=='__main__':sys.exit(command(main))
