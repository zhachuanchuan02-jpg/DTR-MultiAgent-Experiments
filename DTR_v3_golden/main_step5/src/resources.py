"""Per-key reconciliation and one-policy-at-a-time engineering table."""
from common import *
def run():
    s=selection();prim=s['selected'];data=csvrows(ANA/'arms.csv')
    db=dbopen()
    require(db.execute('pragma integrity_check').fetchone()[0]=='ok','sqlite corruption')
    ordered={(x['p'],x['arm']):x for x in data}
    b={(x['p'],x['arm']):x for x in csvrows(AUDIT/'tokens_sql.csv')}
    require(len(data)==len(b)==len(ordered) and set(ordered)==set(b),'arm keys')
    docs=csvrows(ANA/'calls.csv')
    receipts={int(x['id']):x for x in docs}
    checks=Counter()
    def same(x,y,name):
        require(x==y,'resource mismatch '+name);checks[name]+=1
    idx=defaultdict(Counter);events=defaultdict(list);subjects=defaultdict(Counter)
    tag=('prompt_tokens','cached','completion_tokens','reasoning_tokens','total_tokens','cl100k_input','cl100k_output')
    fields=(*tag,'uncached','nonreasoning_output','output_plus_reason_literal','cash_cny','accrued_cny','calls')
    by_key=dict()
    for t in data:
        key=t['p'],t['arm']
        for k in tag:same(int(t[k]),int(b[key][k]),'arm_sql')
        by_key[key]=Counter({k:D(t[k]) for k in fields})
    for y in rows(AUDIT/'certified.jsonl'):
        p,a,ri,k=y['tag'].split('.')
        if k=='full':events[p,a].append(int(ri[0])-(0 if a=='prefix' else 2))
    batch=defaultdict(Counter);arm_sum=defaultdict(Counter);attempts=defaultdict(Counter)
    for z in db.execute('select s.p,s.arm,s.r,s.id,s.status,u.code,u.prompt,u.completion,u.cached,u.reasoning,u.total,u.visible_in,u.visible_out from seats s join usage u using(id)'):
        p=z['p'];a=z['arm'];key=p,a
        x=receipts[z['id']]
        attempts[key]['attempts']+=1
        if z['status']!='ok':
            attempts[key]['failures']+=1
            same((x['prompt_tokens'],x['completion_tokens'],D(x['cash_cny'])),('','',D(0)),'rejected');continue
        used=[z['prompt'],z['cached'],z['completion'],z['reasoning'],z['total'],z['visible_in'],z['visible_out'],
             z['prompt']-z['cached'],z['completion']-z['reasoning'],z['completion']+z['reasoning'],D(x['cash_cny']),D(x['accrued_cny']),1]
        weights=dict(zip(fields,used))
        rr=z['r']-(0 if a=='prefix' else 2)
        batch[p,a,rr].update(weights)
        subjects[p].update(weights)
        arm_sum[key].update(weights)
        if rr<=min(events[key] or [3]):idx[key].update(weights)
    db.close()
    for t in csvrows(ANA/'rounds.csv'):
        for k in fields:same(D(t[k]),batch[t['p'],t['arm'],int(t['within'])][k],'round')
    for t in csvrows(ANA/'questions.csv'):
        for k in fields:same(D(t[k]),subjects[t['p']][k],'question')
    exp=[];summary=[]
    for key,t in ordered.items():
        same(int(t['first']),min(events[key] or [0]),'first_success')
        same(int(t['solved']),int(bool(events[key])),'arm_success')
        same(arm_sum[key]['calls'],8 if key[1]=='prefix' else 12,'quota')
        for k in fields:
            same(D(t[k]),arm_sum[key][k],'full')
            same(D(t['deploy_'+k]),idx[key][k],'deploy')
        exp.append(dict(p=key[0],arm=key[1],phase=phase(key[1]),attempts=attempts[key]['attempts'],unacknowledged=attempts[key]['failures'],effective=int(t['calls']),
                        full_tokens=t['total_tokens'],deployment_tokens=t['deploy_total_tokens'],full_cash=t['cash_cny'],deployment_cash=t['deploy_cash_cny']))
    for a in ARMS:
        for mode,source in [('full',arm_sum),('deploy',idx)]:
            for include_prefix in [0,1]:
                tot=Counter();won=0
                for p in prim:
                    require(not events[p,'prefix'],'selected solved')
                    tot.update(source[p,a]);won+=bool(events[p,a])
                    if include_prefix:tot.update(source[p,'prefix'])
                summary.append(dict(arm=a,mode=mode,include_prefix=include_prefix,n=len(prim),solved=won,**dict(tot)))
    table(ANA/'quota_by_arm.csv',exp);table(ANA/'resource_views.csv',summary)
    pending={}
    for rec in (EV.glob('transport_*.json')):
        v=read(rec);chain=v['readings']
        require(len(chain)>=7 and all(z['matched'] and z['counts']==chain[-1]['counts'] for z in chain[-3:]) and seconds(chain[0]['utc'],chain[-1]['utc'])>=115,'unsettled transport')
        for i,h in zip(v['ids'],v['responses']):
            require(receipts[i]['http']=='0' and receipts[i]['response_sha']==h and i not in pending,'incorrect unknown record')
            pending[i]=rec.name
    require(set(pending)=={i for i,x in receipts.items() if x['provider_outcome']=='transport_failure'},'unreconciled attempt')
    require(sum(x['provider_outcome']=='no_choice' for x in receipts.values())==read(ANA/'BillingAudit.json')['B']['no_choice'],'missing empty receipts')
    put(ANA/'Resources.json',dict(status='PASS',attempts=len(receipts),slots=sum(int(t['calls']) for t in data),arms=len(data),transport_audit=pending,
             tests=dict(checks),differences=0,resource_hash=fhash(ANA/'resource_views.csv'),quota_hash=fhash(ANA/'quota_by_arm.csv')))
    signal('resources PASS',sum(checks.values()))
if __name__=='__main__':run()
