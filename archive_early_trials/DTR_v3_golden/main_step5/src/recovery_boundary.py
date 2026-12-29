"""Unfinished barriers only. Write identifiers for searching backups, never a retry list.
Local build in two versions. No payload, credential, service access or dispatch is recorded.
"""
from recovery_finance import *
from protocol import fixed_request,OPTIONS
def run():
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'expected incident')
    for name in ['src/engine_cooldown.py','src/leanpool_both.py','src/protocol.py','src/replay.py']:
        require(fhash(ROOT/name)==index()[name],'unrecognized protocol')
    qs=read(DATA/'plan.json')['body']['questions'];sel=selection()
    saved=csvrows(OUT/'saved_seats.csv');lost=csvrows(OUT/'no_complete_round.csv')
    timing=rows(LOG/'lean_exceptions.jsonl')
    require(len(timing)==2 and all(r['job']==['M147','rep_on1',5,1] and r['error']=='TimeoutError' for r in timing),'timeout observations')
    previous=Counter(t['req_sha'] for t in saved)
    c=Counter(x['p'] for x in lost);require(c=={'M147':52,'M217':88,'M293':108},'missing group')
    details=[];summary=[]
    for p in sorted(c):
        plan=sel['allocation'][p];ordered=[(a,r) for a in plan['repeat'] for r in [3,4,5]]
        seen=[(a,r) for a,r in ordered if (folder(p,a)/f'{r}.json').is_file()]
        require(seen==ordered[:len(seen)] and (30-len(seen))*4==c[p],'not a continuous prefix')
        arm,r=ordered[len(seen)];snap=read(DATA/'frozen'/(p+'.json'))
        require(sha(snap['body'])==sel['origins'][p]==snap['sha'],'fork')
        old=snap['body']['board'];hidden=plan['mask_order'][:int(arm[-1])]
        prev_arm,prev_r=seen[-1]
        last=read(folder(p,prev_arm)/f'{prev_r}.json')
        if r==3:
            memory=[replay.blank() if i in hidden else v for i,v in enumerate(snap['body']['priv'],1)];board=[]
        else:
            require(prev_arm==arm and prev_r==r-1,'missing round')
            memory=last['body']['priv'];board=last['body']['board']
        for i in S:
            peers=[t for t in board if t['seat']!=i] if core(arm).startswith('on') else []
            first=replay.request(qs[p],r,i,memory[i-1],old,peers,True)[0]
            second=fixed_request(qs[p],r,i,memory[i-1],old,peers,OPTIONS,True)[0]
            require(canonical(first)==canonical(second),'request mismatch')
            h=sha(first)
            details.append(dict(p=p,arm=arm,r=r,seat=i,sha256_canonical_request=h,earlier_identical_bodies=previous[h],
                previous_barrier=last['sha'],frozen=snap['sha'],earliest_after_utc=last['body']['times']['verified'],
                permission='NO_DISPATCH',receipt='raw_unavailable'))
        summary.append(dict(problem=p,complete_rounds=len(seen),complete_arms=len(seen)//3,open_arm=arm,open_round=r,no_round=c[p],beyond_first_gap=c[p]-4))
    n=read(OUT/'FinancePartial.json')
    require(n['unconfirmed_successes']==10 and n['uncommitted_seats']==sum(c.values()),'meter scope')
    table(OUT/'lookup_only_do_not_send.csv',details)
    z=dict(status='DISPATCH_STOPPED',gate=False,closed=False,model_calls=0,lookups=len(details),presumed_unsent_beyond_first_wave=sum(c.values())-12,
        no_permission_to_send=True,unknown_successes_even_if_no_more_empty_choices=10,first_wave=summary,hash_not_unique=sum(v['earlier_identical_bodies']>0 for v in details),
        notes=['These are intended inputs at the first missing barrier, not receipts or a retry queue.',
            'The original M147 validator ran only after a full four-response wave. Two surviving timeout records corroborate the wave, but not the missing response bytes.',
            'The engine advances in fixed order within a problem. Later barriers require a verified predecessor. No credential access or requests in this check.'],
        lookup_digest=fhash(OUT/'lookup_only_do_not_send.csv'))
    put(OUT/'BoundaryPartial.json',z)
    print('Lookup only',z['lookups'],'not unique by body alone',z['hash_not_unique'],'later',z['presumed_unsent_beyond_first_wave'])
if __name__=='__main__':run()
