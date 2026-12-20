"""Chronology and barrier verification. Uses UTC client timestamps with millisecond resolution."""
from common import *
def occupancy(xs):
    seq=sorted([(a,1) for a,b in xs if a<b]+[(b,-1) for a,b in xs if a<b])
    alive=0;tot=Counter();last=None
    for t,d in seq:
        if last:tot[alive]+=round(seconds(last,t)*1000)
        alive+=d;require(alive>=0,'negative occupancy')
        last=t
    require(alive==0,'inflight')
    return {str(k):v/1000 for k,v in sorted(tot.items()) if v>0}
def matcher_replay(workers,by):
    # M118 is an engine restart using the same four receipts, not a separate
    # no-network worker. Bind both partial jobs and the complete second batch.
    v=read(EV/'matcher_boundary.json');k=('M118','on2',4)
    require(v['question']==k[0] and v['plan']==fhash(DATA/'plan.json') and fhash(EV/'matcher_boundary.json')==(EV/'matcher_boundary.sha256').read_text().split()[0],'matcher version')
    xs=sorted(by[k],key=lambda x:int(x['seat']));t=read(folder(*k[:2])/'4.json')['body'];r=t['times']
    require(len(xs)==4 and [int(x['id']) for x in xs]==[10847,10848,10849,10850] and all(x['valid']=='1' and int(x['attempt'])==1 for x in xs),'matcher single model response')
    require([int(x['id']) for x in xs if t['events'][int(x['seat'])-1]['full'].get('local_check')]==v['diagnostic_responses'],'diagnostic cases')
    e=[x for x in rows(LOG/'stops.jsonl') if x['problem']=='elaborated target drift']
    require(len(e)==1 and max(x['end'] for x in xs)<e[0]['utc']<v['utc']<r['begin'],'matcher chronology')
    js=[w for w in workers if tuple(w['job'][:3])==k]
    first=[w for w in js if w['end']<=e[0]['utc']];last=[w for w in js if w['begin']>=r['received'] and w['end']<=r['verified']]
    require(len(js)==6 and sorted(x['job'][3] for x in first)==[1,3] and sorted(x['job'][3] for x in last)==[1,2,3,4],'matcher audit chronology')
    for w in js:
        t0=t['events'][w['job'][3]-1]
        require(w['proof']==t0['verified'] and w['lemma']==bool((t0['lemma'] or {}).get('ok')),'worker outcome changed')
    return [*k,2]
def run():
    calls=csvrows(ANA/'calls.csv')
    by=defaultdict(list);hist=defaultdict(list)
    for row in calls:
        by[row['p'],row['arm'],int(row['r'])].append(row)
        hist[int(row['wave'])].append(row)
    client=occupancy([(x['start'],x['end']) for x in calls])
    workers=rows(LOG/'lean_jobs.jsonl');jobs=[(x['p'],x['arm'],int(x['r']),int(x['seat'])) for x in calls if x['valid']=='1']
    worker_occ=occupancy([(w['begin'],w['end']) for w in workers])
    coverage=Counter(tuple(x['job']) for x in workers)
    require(set(coverage)==set(jobs),'missing lean job')
    from interrupt_audit import local_jobs
    recovered=[matcher_replay(workers,by),local_jobs(workers,by)]
    for fp in sorted(EV.glob('verification_resume_*.json')):
        z=read(fp);p,a,r,i=z['job']
        require(z['new_paid_calls']==z['network_calls']==0 and len(z['receipt_ids'])==4 and read(folder(p,a)/(str(r)+'.json'))['sha']==z['barrier'],'invalid local resume')
        require(set(z['receipt_ids'])=={int(v['id']) for v in by[p,a,r] if v['valid']=='1'},'receipt recovery')
        if not any(t[:3]==z['job'][:3] for t in recovered):recovered.append(z['job'])
    require(all(v==1 or any(k[:3]==tuple(x[:3]) for x in recovered) for k,v in coverage.items()),'unexplained local duplicates')
    resumed=[];intervals=[];tim=[];schedules=defaultdict(list);bands=defaultdict(list)
    for p,a in all_experiments():
        arm_start=None
        for r in ([1,2] if a=='prefix' else [3,4,5]):
            one=read(folder(p,a)/f'{r}.json')['body']
            clock=one['times'];g=by[p,a,r];first=min(x['start'] for x in g);last=max(x['end'] for x in g)
            require(sum(x['valid']=='1' for x in g)==4 and len(set(int(x['seat']) for x in g))==4,'missing barrier')
            if first<clock['begin']:
                prior=[x for x in g if x['start']<clock['begin']]
                require(all(x['end']<=clock['begin'] for x in prior) and any(first<=t['utc']<=clock['begin'] for t in rows(LOG/'stops.jsonl')),'unexplained pre-resume traffic')
                resumed.append(dict(p=p,arm=a,r=r,attempts=len(prior),startup=clock['begin'],first=first))
                for wave in set(x['wave'] for x in prior):
                    z=[x for x in prior if x['wave']==wave]
                    intervals.append((min(x['start'] for x in z),max(x['end'] for x in z)))
            require(first<=last<=clock['received']<=clock['verified'],'impossible wall times')
            since=min(clock['begin'],first)
            intervals.append((clock['begin'],clock['verified']))
            if not arm_start:arm_start=clock['begin']
            schedules[p].append((since,clock['verified'],a,r))
            bands[phase(a)].append((since,clock['verified']))
            tim.append(dict(p=p,arm=a,phase=phase(a),r=r,total_attempts=len(g),begin=since,received=clock['received'],verified=clock['verified'],
               initial=first,wire_end=last,https=seconds(first,last),lean=seconds(clock['received'],clock['verified']),total=seconds(since,clock['verified'])))
    for p,v in schedules.items():
        g=sorted(v)
        require(all(x[1]<=y[0] for x,y in zip(g,g[1:])),'question crossover')
    for e,f in [('prefix','main'),('main','repeat')]:
        if bands[f]:require(max(x[1] for x in bands[e])<=min(x[0] for x in bands[f]),'phase crossover')
    qocc=occupancy(intervals)
    require(max(map(int,client))<=12 and max(map(int,qocc))<=3 and max(map(int,worker_occ))<=2,'cap violation')
    table(ANA/'chronology.csv',tim)
    throttle=rows(LOG/'throttle.jsonl') if (LOG/'throttle.jsonl').exists() else []
    spread=[];prev=None;inter=[]
    for j,g in sorted(hist.items()):
        start=min(x['start'] for x in g);end=max(x['start'] for x in g)
        if prev is not None:inter.append(seconds(prev,start))
        if len(g)==4:spread.append(seconds(start,end))
        prev=start
    start=(LOG/'execution.log').read_text().splitlines()[0].split()[0]
    end=read(EV/'inference_complete.json')['utc']
    out=dict(start=start,end=end,elapsed_s=seconds(start,end),rounds=len(tim),round_total=time_stats([x['total'] for x in tim]),
        https=time_stats([x['https'] for x in tim]),lean=time_stats([x['lean'] for x in tim]),
        per_phase={k:dict(s=seconds(min(x[0] for x in v),max(x[1] for x in v)),rounds=len(v),mean_s=sum(seconds(*x) for x in v)/len(v)) for k,v in bands.items() if v},
        requests_sec=client,lanes_sec=qocc,lean_sec=worker_occ,attempts=len(calls),max_requests=max(map(int,client)),max_q=max(map(int,qocc)),
        http=dict(Counter(x['http'] for x in calls)),wire_latency=time_stats([float(x['latency_s']) for x in calls if x['valid']=='1']),
        stagger=time_stats(inter),min_stagger=min(inter),four_spread=time_stats(spread),backoff_events=sum(x['limit']==2 for x in throttle),worker_checks=len(workers),
        censored_http_outcomes=6,clock_violations=0,restarts=resumed,verification_recoveries=recovered,local_repeat_checks=len(workers)-len(jobs))
    put(ANA/'Traffic.json',out);signal('timing',out['round_total'],out['max_requests'])
if __name__=='__main__':run()
