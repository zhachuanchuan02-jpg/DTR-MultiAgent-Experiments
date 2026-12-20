"""Occupancy and completeness check for the interrupted run, including partial rounds."""
from checkpoint_audit import *
def timing():
    gate=check();recovered=[];call_by=defaultdict(list);groups=defaultdict(list);rows2=[]
    calls=csvrows(OUT/'calls.csv')
    for z in calls:
        k=(z['p'],z['arm'],int(z['r']))
        call_by[k].append(z);groups[int(z['wave'])].append(z)
    for f in EV.glob('verification_resume_*.json'):
        x=read(f);p,a,r,i=x['job']
        require(x['network_calls']==x['new_paid_calls']==0 and x['barrier']==read(folder(p,a)/(str(r)+'.json'))['sha'],'recovery barrier')
        require(set(x['receipt_ids'])=={int(z['id']) for z in call_by[p,a,r] if z['valid']=='1'},'recovery coverage')
        recovered.append(x['job'])
    workers=rows(LOG/'lean_jobs.jsonl')
    recovered.append(traffic.matcher_replay(workers,call_by))
    jobs={tuple(y['job']) for y in workers}
    job=Counter(tuple(t['job']) for t in workers)
    require(all(n==1 or any(tuple(j[:3])==x[:3] for j in recovered) for x,n in job.items()),'uncovered local replay')
    starts=[];spans=[];records=[];by_question=defaultdict(list);wire_intervals=[];hist=Counter()
    for w,xs in groups.items():
        x0=min(x['start'] for x in xs);x1=max(x['end'] for x in xs)
        starts.append(x0);wire_intervals.append((x0,x1))
        if len(xs)==4:spans.append(seconds(x0,max(x['start'] for x in xs)))
    starts.sort()
    exits=rows(LOG/'stops.jsonl');active=set();seen=set()
    for k,b in sorted(call_by.items()):
        p,a,r=k
        f=folder(p,a)/(str(r)+'.json')
        first=min(x['start'] for x in b);last=max(x['end'] for x in b);ix=[int(x['seat']) for x in b if x['valid']=='1']
        require(len(ix)==len(set(ix)),'duplicate')
        if not f.exists():
            require(len(ix)<4 and all(x['valid']=='1' or x['http']=='403' for x in b),'unaccounted open barrier')
            for j in {x['wave'] for x in b}:
                zz=[x for x in b if x['wave']==j]
                rows2.append((min(x['start'] for x in zz),max(x['end'] for x in zz)))
            by_question[p].append((first,last));active.add(k)
            continue
        require(sorted(ix)==[1,2,3,4],'missing seat of closed barrier')
        seen.update((p,a,r,i) for i in S)
        z=read(f)['body']['times'];begin=min(first,z['begin']);end=z['verified']
        if first<z['begin']:
            require(any(first<=u['utc']<=z['begin'] for u in exits),'replay without interruption')
            for wid in set(t['wave'] for t in b if t['start']<z['begin']):
                zz=[x for x in b if x['wave']==wid]
                rows2.append((min(x['start'] for x in zz),max(x['end'] for x in zz)))
        rows2.append((z['begin'],end))
        require(first<=last<=z['received']<=end,'completion order')
        by_question[p].append((begin,end));hist[phase(a)]+=1
        records.append(dict(p=p,arm=a,phase=phase(a),r=r,attempts=len(b),first=first,last=last,verified=end,
                    https=seconds(first,last),lean=seconds(z['received'],end),total=seconds(begin,end)))
    require(len(active)==3 and jobs==seen and len(records)==5552,'round scope')
    for p,windows in by_question.items():
        times=sorted(windows);require(all(x[1]<=y[0] for x,y in zip(times,times[1:])),'question crossover')
    co=traffic.occupancy([(x['start'],x['end']) for x in calls])
    jo=traffic.occupancy([(x['begin'],x['end']) for x in workers])
    qo=traffic.occupancy(rows2)
    wa=traffic.occupancy(wire_intervals)
    require(max(map(int,co))<=12 and max(map(int,qo))<=3 and max(map(int,wa))<=3 and max(map(int,jo))<=2,'excess concurrency')
    stage={}
    for tag in ('prefix','main','repeat'):
        part=[z for z in records if z['phase']==tag]
        phase_calls=[t for t in calls if t['phase']==tag]
        stage[tag]=dict(complete_barriers=len(part),effective=sum(int(t['valid']) for t in phase_calls),elapsed=seconds(min(t['start'] for t in phase_calls),max(t['end'] for t in phase_calls)),rounds=time_stats([t['total'] for t in part]))
    table(OUT/'chronology_all_complete.csv',records)
    t0=min(x['start'] for x in calls);t1=max(x['end'] for x in calls)
    out=dict(status='INTERIM',start=t0,end=t1,elapsed_s=seconds(t0,t1),attempts=len(calls),rounds=len(records),open_barriers=len(active),
        recoveries=recovered,phase=stage,wire=time_stats([t['https'] for t in records]),lean=time_stats([t['lean'] for t in records]),
        round_total=time_stats([t['total'] for t in records]),closed_workers=len(workers),throttle=rows(LOG/'throttle.jsonl'),
        max_requests=max(map(int,co)),max_q=max(map(int,qo)),max_waves=max(map(int,wa)),max_lean=max(map(int,jo)),
        requests_sec=co,lanes_sec=qo,worker_sec=jo,clock_violations=0,question_overlap=0,stagger=time_stats([seconds(x,y) for x,y in zip(starts,starts[1:])]))
    put(OUT/'Traffic.json',out)
    print('boundaries',out['rounds'],len(active),out['max_requests'],out['max_q'],out['max_lean'],out['round_total'])
if __name__=='__main__':timing()
