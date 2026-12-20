"""Offline independent comparison of the actual 22,390-slot interruption and the final ledger.
The six attempts have no model receipt. Reconciliation only records proven service failures.
"""
from common import *
from itertools import zip_longest
CD=ROOT/'checkpoint_22390'
IDS=set(range(22491,22497))
K=['input_tokens','cache_read_tokens','output_tokens','reasoning_tokens','total_tokens','success_calls','failed_calls','total_calls']
def prior():
    x=read(CD/'boundary.json')
    require(x['ledger']==fhash(CD/'main.sqlite') and x['manifest']==fhash(CD/'remaining.csv'),'second archive integrity')
    c=sqlite3.connect((CD/'main.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    c.row_factory=sqlite3.Row
    return c
def verify(c,meters,final=True):
    x=read(CD/'boundary.json');o=prior()
    cancel=read(EV/'transport_22491.json');chain=read(CD/'meter_readings.json')
    require(cancel['source']==fhash(ROOT/'src/reconcile_22390.py') and cancel['checkpoint']==fhash(CD/'boundary.json') and set(cancel['ids'])==IDS,'transport evidence')
    require(json.loads(c.execute("select v from state where k='transport.22491'").fetchone()[0])==cancel,'interruption ledger')
    require(o.execute('pragma integrity_check').fetchone()[0]=='ok','old sqlite')
    confirmed=[]
    for t in ['seats','usage','meters','waves']:
        query='select * from '+t+' where id<=? order by id'
        last=o.execute('select max(id) from '+t).fetchone()[0]
        n=0
        for a,b in zip_longest(o.execute(query,(last,)),c.execute(query,(last,))):
            require(a is not None and b is not None and a['id']==b['id'],'missing preexisting row')
            changed={k for k in a.keys() if a[k]!=b[k]}
            if t=='seats' and a['id'] in IDS:
                require(changed=={'status','answer','response_sha','end'} and a['status']=='inflight' and b['status']=='failed','bad cancellation change')
                new=json.loads(b['answer'])
                require(new['failure']=='ExternalCancellationNoReceipt' and new['local_reconciliation'] and not new['valid'] and new['http']==0 and new['latency_s'] is None,'unknown response')
                require(new['proof']==fhash(CD/'meter_readings.json') and new['utc_start']==a['begin'] and new['utc_end']==b['end']==chain['readings'][0]['utc'],'censored interval')
                require(sha(new)==b['response_sha']==cancel['responses'][cancel['ids'].index(a['id'])] and new['request_sha']==a['reqsha'],'unchanged request')
                u=c.execute('select * from usage where id=?',(a['id'],)).fetchone()
                require(u['code']==0 and all(u[g] is None for g in ['prompt','cached','completion','reasoning','total','seconds']),'imputed usage')
            elif t=='waves' and a['id'] in {5689,5690}:
                require(changed=={'after_meter'} and a['after_meter'] is None and b['after_meter']==cancel['readings'][-1]['idx'],'interrupted wave')
            else:require(not changed,'altered history '+t)
            if t=='seats' and a['status']=='ok':
                confirmed.append([a[k] for k in ['p','arm','r','i','id','reqsha','response_sha']])
            n+=1
        require(n==last,'historical rows')
    require(sha(sorted(confirmed))==x['prior_sha'] and len(confirmed)==22390,'preexisting success')
    require(len(cancel['readings'])==8 and len(chain['readings'])==7 and seconds(cancel['readings'][0]['utc'],cancel['readings'][-1]['utc'])>=115,'independent read duration')
    require(fhash(CD/'interrupted/cost.jsonl')==x['cost'] and meters[:11431]==rows(CD/'interrupted/cost.jsonl'),'meter prefix')
    for j,z in enumerate(cancel['readings']):
        s=meters[z['idx']-1]
        if j<7:require(all(s[k]==v for k,v in chain['readings'][j].items()),'missing raw reading')
        require([s[k]-meters[0][k] for k in K]==[12088463,16167808,30027452,13808111,58283723,22395,92,22487],'provider counter')
        require([s[k]-meters[11430][k] for k in K]==[3942,0,3526,470,7468,2,6,8],'late unit delta')
    require(tuple(o.execute("select sum(prompt-cached),sum(cached),sum(completion),sum(reasoning),sum(total) from usage where id in (22489,22490)").fetchone())==(3942,0,3526,470,7468),'late receipts')
    o.close()
    todo={(y['p'],y['arm'],int(y['r']),int(y['seat'])):y for y in csvrows(CD/'remaining.csv')}
    require(len(todo)==330 and not set(todo)&{tuple(v[:4]) for v in confirmed},'eligibility')
    paid=set();count=0;cost=0;codes=Counter();newrows=[]
    for row in c.execute("select s.*,u.code,u.total from seats s left join usage u using(id) where s.id>22496 order by s.id"):
        key=row['p'],row['arm'],row['r'],row['i']
        require(key in todo and key not in paid and row['begin']>cancel['utc'],'outside follow-up scope')
        if row['status']=='ok':
            paid.add(key);cost+=row['total']
            newrows.append(dict(**todo[key],id=row['id'],tokens=row['total'],request_hash=row['reqsha'],response_hash=row['response_sha']))
        count+=1;codes[row['code']]+=1
    if final:
        require(paid==set(todo) and len(paid)==330 and not codes[403] and not codes[None],'recovery not complete')
        require(cost+58283723==c.execute('select total from totals').fetchone()[0],'token sum')
        table(ANA/'last_330.csv',newrows)
    return dict(unchanged_successes=22390,late_successes=2,late_tokens=7468,interrupted=6,provider_failed_delta=6,residual_tokens=0,
      meters=8,new_successes=len(paid),new_attempts=count,incremental_tokens=cost,codes=dict(codes),overlap=0,stage3=0)
def local_jobs(workers,by):
    partial=CD/'interrupted/lean_jobs.jsonl'
    require(read(EV/'transport_22491.json')['old_lean_jobs']==fhash(partial),'interrupted verification digest')
    k=('M147','rep_on1',5)
    before=rows(partial)
    require(workers[:len(before)]==before,'local log edited')
    pri=[t for t in before if tuple(t['job'][:3])==k]
    require(sorted(t['job'][3] for t in pri)==[2,3,4],'prior partial local jobs')
    block=read(folder(*k[:2])/'5.json')['body']
    require(sorted(int(t['id']) for t in by[k])==[22461,22462,22463,22464] and all(t['valid']=='1' for t in by[k]),'repeated inference')
    for job in [v for v in workers if tuple(v['job'][:3])==k]:
        e=block['events'][job['job'][3]-1]
        require((job['proof'],job['lemma'])==(e['verified'],bool((e['lemma'] or {}).get('ok'))),'local recovery conflict')
    late=[x for x in workers[len(before):] if tuple(x['job'][:3])==k]
    require({x['job'][3] for x in late}==set(S),'incomplete local replay')
    return [*k,1]
if __name__=='__main__':
    print(verify(dbopen(),rows(LOG/'cost.jsonl'),(EV/'inference_complete.json').exists()))

