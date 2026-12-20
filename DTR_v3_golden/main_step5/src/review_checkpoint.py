"""Aggregate only fully paired initial and repeated blocks during a pause.
Uses all usage including incomplete repeats for money reconciliation.
Never asserts that the experiment or the final audit is complete.
"""
from common import *
import money,stats_a
def snapshot(extra_meters=None):
    db=dbopen();db.execute('begin')
    require(not db.execute("select 1 from seats where status not in ('ok','failed')").fetchone(),'not idle')
    n=db.execute('select count(*) from seats').fetchone()[0]
    loc=ROOT/'work'/('pause_'+str(n));loc.mkdir(parents=True,exist_ok=True)
    m=rows(LOG/'cost.jsonl');require(len(m)==db.execute('select count(*) from meters').fetchone()[0],'meters')
    if extra_meters:
        require(all(t['utc']>m[-1]['utc'] and t['success_calls']==m[-1]['success_calls'] and t['total_tokens']==m[-1]['total_tokens'] for t in extra_meters),'unexpected activity')
        m.extend(extra_meters)
    money.ANA=stats_a.ANA=stats_a.AUDIT=loc
    high,cash=money.cashpath(m)
    good,bad=money.readseats(db)
    cc=money.checkcounts(m,good,bad)
    hh=money.verifyguard(db,good+bad,m,high)
    alloc=money.allocate(m,cash,good,bad)
    for x in good:
        require(x['valid'] and x['total_tokens']>=x['completion_tokens']>=x['reasoning_tokens'],'usage order')
    sql=tuple(db.execute('select sum(prompt-cached),sum(cached),sum(completion),sum(reasoning),sum(total) from usage where code=200').fetchone())
    require(list(sql)==cc['token_totals'],'billing checkpoint')
    u=selection();paired=[p for p in u['repeated'] if all((DATA/'blocks'/p/('rep_'+z+'.json')).exists() for z in ARMS)]
    rem=2560+120*(len(u['selected'])+len(u['repeated']))-len(good)
    sched={**u,'repeated':paired}
    stats_a.selection=lambda:sched
    def ex():
        for p,a in all_experiments():
            if not a.startswith('rep_') or p in paired:yield p,a
    stats_a.all_experiments=ex
    ot=[]
    started={}
    for x in good+bad:
        z=x['p'],x['arm'],x['r']
        started[z]=min(x['start'],started.get(z,x['start']))
    for p,a in ex():
        for r in ([1,2] if a=='prefix' else [3,4,5]):
            t=read(folder(p,a)/(str(r)+'.json'))['body']['times']
            total=seconds(min(t['begin'],started[p,a,r]),t['verified'])
            ot.append(dict(p=p,arm=a,r=r,total=total))
    table(loc/'chronology.csv',ot)
    grouped={(p,a) for p,a in ex()}
    nums=[sum(x[k] for x in good if (x['p'],x['arm']) in grouped) for k in ['uncached','cached','completion_tokens','reasoning_tokens','total_tokens']]
    require(list(sql)==[t+sum(x[k] for x in good if (x['p'],x['arm']) not in grouped) for k,t in zip(['uncached','cached','completion_tokens','reasoning_tokens','total_tokens'],nums)],'checkpoint totals')
    put(loc/'BillingAudit.json',dict(status='INTERIM',A=dict(scope='complete question blocks only',counts=dict(token_totals=nums)),all_billed=cc))
    stats_a.run()
    part=read(loc/'statsA.json')
    used=sum(x['calls'] for x in part['account'].values())
    require(used==20560+len(paired)*120 and used<=len(good),'wrong subcohort')
    result=dict(status='INTERIM',missing_effective=rem,account_counts=cc,account_cash=cash,guard=hh,allocation=alloc,paired=len(paired),
                counted=used,unpaired_but_billed=len(good)-used)
    put(loc/'snapshot.json',result)
    print(result)
if __name__=='__main__':snapshot()
