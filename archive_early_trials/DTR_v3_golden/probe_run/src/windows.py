"""Estimate block prices inside observed cash increments, including separate tail accruals."""
from accounting import *
def run():
    c=sqlite3.connect((LOG/'probe.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    c.row_factory=sqlite3.Row
    seats=[dict(x,result=json.loads(x['answer'])) for x in c.execute("select * from seats where status='ok' order by end,id")]
    c.close()
    fin=read(AUDIT/'financial_audit.json')
    n=len(seats);bills=rows(LOG/'cost.jsonl');initial=bills[0];peak=D(initial['used']);opening=peak
    wt=[fee(x['result']['usage']) for x in seats]
    cum=[D(0)]+list(itertools.accumulate(wt))
    pos=0;increments=[];seat_rows=[];ambiguous=[]
    def record(lo,hi,idx,charged,priced):
        mass=cum[hi]-cum[lo]
        require(hi>lo and mass>0,'cost window')
        for j in range(lo,hi):
            s=seats[j];x=wt[j]/mass
            seat_rows.append(dict(id=s['id'],order=j+1,p=s['p'],arm=s['arm'],round=s['r'],seat=s['i'],meter=idx,
                cash=charged*x,accrued=priced*x,tail=int(not idx),weight=wt[j],end=s['end']))
    prev_abs=0
    for b in bills:
        curr=D(b['used'])
        if curr<=peak:continue
        have=b['success_calls']-initial['success_calls'];delta=curr-peak
        lo=pos+1
        require(lo<=have<=n,'multiple cash increments without usage')
        ranked=sorted((abs(cum[k]-cum[pos]-delta),k) for k in range(lo,have+1))
        dist,k=ranked[0];sep=(ranked[1][0]-dist) if len(ranked)>1 else None
        absolute=min((abs(cum[h]-(curr-opening)),h) for h in range(prev_abs+1,have+1))[1]
        if absolute!=k:ambiguous.append((b['idx'],k,absolute))
        record(pos,k,b['idx'],delta,delta)
        increments.append(dict(meter=b['idx'],utc=b['utc'],delta=str(delta),reported_successes=have,
             incremental_cut=k,absolute_cut=absolute,residual=norm(dist),runner_up_gap=norm(sep) if sep is not None else '',
             segment_cost_weight=norm(cum[k]-cum[pos]),time_of_last_local_response=seats[k-1]['end']))
        peak=curr;pos=k;prev_abs=absolute
    tail=cum[-1]-cum[pos]
    if pos<n:record(pos,n,0,D(0),tail)
    require(peak-opening==D(fin['cash']['billed']) and len(seat_rows)==n,'window completeness')
    grouped=defaultdict(list)
    for row in seat_rows:grouped[row['p'],row['arm']].append(row)
    blocks=[]
    for (p,a),g in sorted(grouped.items()):
        require(len(g)==(8 if a=='prefix' else 12),'coverage')
        blocks.append(dict(p=p,arm=a,n=len(g),cash=sum(x['cash'] for x in g),accrued=sum(x['accrued'] for x in g),
            weight=sum(x['weight'] for x in g),tail=sum(x['tail'] for x in g)))
    for data in [blocks,seat_rows]:
        require(abs(sum(x['cash'] for x in data)-(peak-opening))<D('1e-12') and abs(sum(x['accrued'] for x in data)-(peak-opening+tail))<D('1e-12'),'sum mismatch')
    def report(prefix):
        x=[v for v in blocks if (v['arm']=='prefix')==prefix]
        return dict(cash=stats([u['cash'] for u in x]),accrued=stats([u['accrued'] for u in x]),
              full_windows_only=stats([u['cash'] for u in x if not u['tail']]),model=stats([u['weight'] for u in x]))
    def render(xs):return [{k:format(v,'.10f') if type(v)==D else v for k,v in x.items()} for x in xs]
    table(AUDIT/'window_allocations.csv',render(blocks))
    table(AUDIT/'window_seats.csv',render(seat_rows))
    table(AUDIT/'window_cuts.csv',increments)
    out=dict(billed=str(peak-opening),paid_health=fin['cash']['stable_tail'],increments=len(increments),
        residual_max=max(x['residual'] for x in increments),boundary_disagreements=ambiguous,
        cut=pos,total=n,model_unposted_seats=n-pos,model_unposted_cny=norm(tail),whole_run=norm(peak-opening+tail),
        available_after_model=norm(D(fin['cash']['balance'])-tail),prefix=report(True),suffix=report(False))
    put(AUDIT/'window_costs.json',out);print(out)
if __name__=='__main__':run()
