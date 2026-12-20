"""Occupancy at the client; no claim about the provider's internal scheduling."""
from accounting import *
def run():
    c=sqlite3.connect((LOG/'probe.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    c.row_factory=sqlite3.Row
    seq=[]
    for x in c.execute('select * from seats order by id'):
        raw=json.loads(x['answer'])
        seq.append(dict(id=x['id'],p=x['p'],arm=x['arm'],r=x['r'],i=x['i'],attempt=x['attempt'],wave=x['wave'],
            sent=raw['utc_start'],end=raw['utc_end'],seconds=raw['latency_s'],code=raw['http']))
    c.close()
    waves=defaultdict(list)
    for row in seq:waves[row['wave']].append(row)
    events=[]
    for x in seq:events.extend([(x['sent'],1,x['id']),(x['end'],-1,x['id'])])
    active={};occupancy=Counter();profile=Counter();last=None
    for t,d,i in sorted(events):
        if last is not None:
            ms=round(span(last,t)*1000)
            occupancy[len(active)]+=ms
            profile[len(set(x['p'] for x in active.values()))]+=ms
        if d<0:del active[i]
        else:
            active[i]=seq[i-1];require(active[i]['id']==i,'missing id')
            row=active[i]
            row['overlap_at_send']=len(active)
            row['active_problems']=len(set(t['p'] for t in active.values()))
            require(sum(x['p']==row['p'] for x in active.values())<=4,'more than four seats per problem')
        last=t
    require(not active and max(profile)<=3 and max(occupancy)<=12,'in-flight ceiling')
    hist=[]
    for w,g in waves.items():
        wl=min(x['sent'] for x in g)
        wh=max(x['sent'] for x in g)
        k=sum(1 for x in seq if x['sent']<=wh<x['end'])
        hist.append(dict(wave=w,p=g[0]['p'],arm=g[0]['arm'],round=g[0]['r'],initial=g[0]['attempt']==1,size=len(g),
            start=wl,end=max(x['end'] for x in g),start_spread=span(wl,wh),outstanding_after_last_dispatch=k,
            http429=sum(x['code']==429 for x in g),http503=sum(x['code']==503 for x in g)))
    table(AUDIT/'traffic.csv',seq);table(AUDIT/'waves.csv',hist)
    buckets={}
    for name,pred in [('1-8',lambda x:x<=8),('9-12',lambda x:x>8)]:
        x=[u for u in hist if pred(u['outstanding_after_last_dispatch']) and u['initial']]
        buckets[name]=dict(waves=len(x),attempts=sum(z['size'] for z in x),http429=sum(z['http429'] for z in x),http503=sum(z['http503'] for z in x))
    active_s=(sum(occupancy.values())-occupancy[0])/1000
    out=dict(peak=max(occupancy),problem_peak=max(profile),time_at_12_s=occupancy[12]/1000,
        time_at_3_problems_s=profile[3]/1000,wire_active_s=active_s,
        time_by_simultaneous_problems={str(k):v/1000 for k,v in profile.items()},
        time_by_simultaneous_requests={str(k):v/1000 for k,v in occupancy.items()},
        initial_by_client_load=buckets,first_send_spread=stats([v['start_spread'] for v in hist if v['initial']]),
        retry_attempts=sum(x['attempt']>1 for x in seq),retried_seats=len({(x['p'],x['arm'],x['r'],x['i']) for x in seq if x['attempt']>1}))
    put(AUDIT/'occupancy.json',out);print(out)
if __name__=='__main__':run()
