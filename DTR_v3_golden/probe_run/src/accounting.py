"""Replicate cash and usage without importing the dispatcher's ledger module."""
from base import *
from collections import Counter,defaultdict
import sqlite3,math,statistics,csv,sys,itertools
def dt(s):return datetime.datetime.fromisoformat(s)
def span(a,b):return (dt(b)-dt(a)).total_seconds()
def table(path,items):
    with path.open('w',encoding='utf-8',newline='') as f:
        if items:
            w=csv.DictWriter(f,fieldnames=list(items[0]));w.writeheader();w.writerows(items)
def units(u):
    hit=u.get('cached_tokens',u.get('prompt_cache_hit_tokens',u.get('cache_read_input_tokens',0)))
    inp=u['prompt_tokens']-hit;out=u['completion_tokens']
    require(inp>=0 and hit>=0 and 0<=out<=4096 and inp+hit+out==u['total_tokens'],'usage fields')
    return inp,hit,out,u.get('reasoning_tokens',0),u['total_tokens']
def fee(u):
    a,b,c,*_=units(u)
    return (D(7026377)*a+D(724626)*b+D(18896265)*c)/10**12
K=['input_tokens','cache_read_tokens','output_tokens','reasoning_tokens','total_tokens']
def norm(s):return str(s.quantize(D('.000001')))
def quant(v,p):return sorted(v)[max(0,math.ceil(len(v)*p)-1)]
def stats(v):
    if not v:return dict(n=0,mean=None,median=None,p90=None,max=None,total=0)
    return dict(n=len(v),mean=round(float(sum(v)/len(v)),6),median=round(float(statistics.median(v)),6),
                p90=round(float(quant(v,.9)),6),max=round(float(max(v)),6),total=round(float(sum(v)),6))
def verify_cash(db,bills,succ,failed):
    first=bills[0];last=bills[-1]
    require([x['idx'] for x in bills]==list(range(1,len(bills)+1)),'meter sequence')
    require(all(x['currency']=='CNY' and x['summary_total']==first['summary_total'] for x in bills),'currency or ceiling')
    # A. Independent JSONL amount high and final cumulative meter counters.
    high=max(D(x['used']) for x in bills)
    cash=high-D(first['used'])
    changes=[last[k]-first[k] for k in K]
    want=[sum(x) for x in zip(*(units(x['result']['usage']) for x in succ))]
    require(changes==want and len(succ)==last['success_calls']-first['success_calls'],'raw bill mismatch')
    f=last['failed_calls']-first['failed_calls']
    rejects=Counter(a['result']['http'] for a in failed)
    require(0<=len(failed)-f<=rejects[429] and last['total_calls']-first['total_calls']==len(succ)+f,'unexplained denial')
    # B. SQL cumulative maximum, then sum only the new increments. Compare the full
    # numeric meter stream to its separately fsynced file, including temporary dips.
    sql="""WITH rises AS (SELECT id, max(cast(round(cast(used as real)*10000) as int))
        OVER (order by id rows unbounded preceding) h FROM meters),
        delta AS (SELECT id,h-lag(h) OVER (order by id) inc FROM rises) SELECT sum(inc) FROM delta"""
    second=D(db.execute(sql).fetchone()[0])/10000
    ledger=[dict(json.loads(r['body']),idx=r['id']) for r in db.execute('select * from meters order by id')]
    require(ledger==bills and second==cash,'independent cash discrepancy')
    # Reverse all counter differences and compare with the raw per-seat totals
    # aggregated separately by SQL JSON functions.
    back=[sum(x[k]-y[k] for x,y in zip(ledger[:0:-1],ledger[-2::-1])) for k in K]
    usage_sql=db.execute("""select sum(json_extract(answer,'$.usage.prompt_tokens')),
       sum(coalesce(json_extract(answer,'$.usage.cached_tokens'),json_extract(answer,'$.usage.prompt_cache_hit_tokens'),json_extract(answer,'$.usage.cache_read_input_tokens'),0)),
       sum(json_extract(answer,'$.usage.completion_tokens')),sum(coalesce(json_extract(answer,'$.usage.reasoning_tokens'),0)),sum(json_extract(answer,'$.usage.total_tokens'))
       from seats where status='ok'""").fetchone()
    require(back==[usage_sql[0]-usage_sql[1],*usage_sql[1:]]==want,'usage reconstruction B')
    actual=sum(fee(s['result']['usage']) for s in succ)
    require(cash<45 and actual<45,'budget')
    return dict(baseline=first['used'],total=first['summary_total'],last=last['used'],high=str(high),billed=str(cash),second=str(second),
       balance=str(D(first['summary_total'])-high),success=len(succ),desk_failed=f,local_failed=len(failed),unrecorded_rejections=len(failed)-f,
       usage=dict(zip(K,changes)),meters=len(bills),decreases=sum(D(x['used'])<D(y['used']) for x,y in zip(bills[1:],bills)),
       cost_model=norm(actual),model_less_cash=norm(actual-cash),stable_tail=all(all(x[k]==last[k] for k in ['used','total_calls']+K) for x in bills[-3:]))
def account_windows(good,bills,money):
    # The API exposes no bill keyed by request. Use an auditable price allocation,
    # with actual paid totals and a separately displayed estimate of unposted usage.
    ordered=sorted(good,key=lambda s:s['end'])
    base=bills[0];total=D(money['billed']);each=[fee(x['result']['usage']) for x in ordered]
    costs=[D(0)]+list(itertools.accumulate(each))
    before=0;peak=D(base['used']);windows=[];posted={};net=D(0)
    for x in bills:
        h=D(x['used'])
        if h<=peak:continue
        amount=h-peak;peak=h
        stop=min(len(ordered),x['success_calls']-base['success_calls'])
        if stop<=before:continue
        # Indicative cut in local finish order only. Aggregate prices are independent of this diagnostic.
        ranks=sorted((abs(costs[j]-costs[before]-amount),j) for j in range(before+1,stop+1))
        gap,cut=ranks[0]
        windows.append(dict(meter=x['idx'],utc=x['utc'],amount=str(amount),cash_total=str(h-D(base['used'])),
            server_success=stop,indicative_end=cut,weight_residual=norm(gap),next_best_margin=norm(ranks[1][0]-gap) if len(ranks)>1 else ''))
        before=cut
    table(AUDIT/'cash_windows.csv',windows)
    model=sum(each)
    # Separate cash-only pro rata and all-used price. If the cash counter has
    # settled, calibrate to it. If lag is material, do not spend the tail twice.
    tail=max(D(0),model-total)
    adjusted=max(total,model) if abs(model-total)>D('.002') else total
    require(model>0 and total>0,'no measurable billing')
    groups=defaultdict(list);prices=[]
    for s,c in zip(ordered,each):
        u=s['result']['usage'];part=c/model
        s['cash_part']=total*part;s['estimate']=adjusted*part
        groups[s['p'],s['arm']].append(s)
        prices.append(dict(id=s['id'],p=s['p'],arm=s['arm'],r=s['r'],i=s['i'],end=s['end'],
              input=units(u)[0],cached=units(u)[1],output=units(u)[2],weight_cny=norm(c),
              cash_prorated_cny=norm(s['cash_part']),used_est_cny=norm(s['estimate'])))
    table(AUDIT/'cost_by_seat.csv',prices)
    records=[]
    for (p,a),g in sorted(groups.items()):
        require(len(g)==(8 if a=='prefix' else 12),'incomplete arm')
        records.append(dict(p=p,arm=a,n=len(g),begin=min(s['begin'] for s in g),end=max(s['end'] for s in g),
          raw_weight=norm(sum(fee(s['result']['usage']) for s in g)),cash_prorated_cny=norm(sum(s['cash_part'] for s in g)),
          used_est_cny=norm(sum(s['estimate'] for s in g))))
    table(AUDIT/'cost_by_block.csv',records)
    def get(col,isprefix):return stats([D(r[col]) for r in records if (r['arm']=='prefix')==isprefix])
    return dict(prefix_cash=get('cash_prorated_cny',True),suffix_cash=get('cash_prorated_cny',False),prefix=get('used_est_cny',True),suffix=get('used_est_cny',False),
        payment_increments=len(windows),unit_cash_available=sum(any(t in s['result']['usage'] for t in ('amount','cost','total_cost')) for s in good),
        weighted_total=norm(adjusted),pending_est=norm(max(D(0),adjusted-total)),balance_after_est=norm(D(money['balance'])-max(D(0),adjusted-total)),
        model_rates_per_M=[7.026377,.724626,18.896265],per_block_method='proportional to response usage, not named provider invoices')
def overlap(xs):
    a=peak=0
    for _,change in sorted([(begin,1) for begin,end in xs]+[(end,-1) for begin,end in xs]):
        a+=change;peak=max(peak,a);require(a>=0,'negative occupancy')
    require(a==0,'unreleased capacity')
    return peak
def verify_waves(db,seats,meters):
    waves=[dict(x) for x in db.execute('select * from waves order by id')]
    seen=[];max_exposure=0;max_held=0;joined=defaultdict(list)
    for s in seats:joined[s['wave']].append(s)
    for w in waves:
        this=joined[w['id']]
        require(this and all((x['p'],x['arm'],x['r'],x['attempt'])==(w['p'],w['arm'],w['r'],w['try']) for x in this),'wrong wave')
        require(len(this)==len({x['i'] for x in this}) and (w['try']>1 or len(this)==4),'duplicate or incomplete wave')
        at=meters[w['meter_id']-1]
        require(w['after_meter'] and w['after_meter']>w['meter_id'] and at['utc']<=w['utc']<=min(x['begin'] for x in this),'meter order')
        min_live=sum(t['hold_u'] for t in seen if t['end']>w['utc'])
        require(w['held_u']>=min_live,'lost live reserve')
        high=max(D(x['used']) for x in meters[:w['meter_id']])-D(meters[0]['used'])
        require(w['high_u']==int(high*10**6),'incorrect high')
        for t in this:
            size=300+sum(len(x['content'].encode()) for x in json.loads(t['request'])['messages'])
            require(0<size<=30000 and t['hold_u']==max(550000,20*size+60*4096),'guard reserve')
        require(sum(x['hold_u'] for x in this)==w['add_u'] and w['accrual_u']>=w['high_u']+100000,'under-reserved')
        require(w['accrual_u']+w['held_u']+w['add_u']==w['exposure_u']<41000000,'budget bypass')
        max_exposure=max(max_exposure,w['exposure_u']);max_held=max(max_held,w['held_u']+w['add_u'])
        seen+=this
    require(len(seen)==len(seats),'unmetered request')
    return dict(waves=len(waves),peak_exposure=max_exposure/1e6,max_reserved=max_held/1e6,guard_mismatch=0)
def chronology(seats):
    intervals=[(s['result']['utc_start'],s['end']) for s in seats]
    t0=min(i[0] for i in intervals);last=max(i[1] for i in intervals)
    by=defaultdict(list);rounds=[];problem=defaultdict(list);blocks=defaultdict(list)
    for s in seats:by[s['p'],s['arm'],s['r']].append(s)
    for (p,a,r),group in sorted(by.items()):
        times=read(DATA/'rounds'/p/a/f'{r}.json')['body']['times']
        start=min(x['result']['utc_start'] for x in group);end=max(x['end'] for x in group)
        require(times['begin']<=start<end<=times['received']<=times['verified'],'round chronology')
        blocks[p,a].append((times['begin'],times['verified']))
        problem[p,a=='prefix'].append((times['begin'],times['verified']))
        y=dict(p=p,arm=a,r=r,attempts=len(group),start=times['begin'],first_wire=start,last_response=end,verified=times['verified'],
               https_s=span(start,end),barrier_s=span(times['begin'],times['received']),lean_s=span(times['received'],times['verified']),total_s=span(times['begin'],times['verified']))
        rounds.append(y)
    require(len(rounds)*4==sum(s['status']=='ok' for s in seats),'round seats')
    for g in list(blocks.values())+list(problem.values()):
        times=sorted(g)
        require(all(t[1]<=u[0] for t,u in zip(times,times[1:])),'question overlap')
    problem_windows=[(min(x[0] for x in v),max(x[1] for x in v)) for v in problem.values()]
    peak_q=overlap(problem_windows);peak=overlap(intervals)
    require(peak<=12 and peak_q<=3,'concurrency')
    suffix=[x for x in rounds if x['arm']!='prefix'];pr=[x for x in rounds if x['arm']=='prefix']
    if suffix:
        require(min(x['start'] for x in suffix)>max(x['verified'] for x in pr),'phase crossover')
        sched=read(DATA/'selection.json')['allocation']
        for p,plan in sched.items():
            seq=sorted((min(k[0] for k in v),a) for (q,a),v in blocks.items() if q==p and a!='prefix')
            require([a for t,a in seq]==plan['order'],'arm order')
    end=read(EV/'inference_complete.json')['utc']
    logs=(LOG/'execution.log').read_text().splitlines()
    process_start=next(k.split()[0] for k in logs if 'starting lean workers' in k)
    recovery_begin=next((x['first'] for x in [read(EV/'gateway_established.json')] if x),None) if (EV/'gateway_established.json').exists() else None
    repair_s=0
    if recovery_begin:
        first=max(x['verified'] for x in rounds if x['p'] in ('P01','P02','P03') and x['r']==1)
        second=min(x['first_wire'] for x in rounds if x['r']==2)
        repair_s=span(first,second)
    table(AUDIT/'timing_rounds.csv',rounds)
    apps=[]
    for (p,a),g in blocks.items():
        start=min(v[0] for v in g);stop=max(v[1] for v in g)
        apps.append(dict(p=p,arm=a,start=start,end=stop,seconds=span(start,stop),active_seconds=sum(span(x,y) for x,y in g)))
    table(AUDIT/'timing_blocks.csv',apps)
    workerrows=rows(LOG/'lean_jobs.jsonl')
    require(len(workerrows)==len({tuple(w['job']) for w in workerrows})==len(by)*4,'worker collisions')
    require({tuple(x['job']) for x in workerrows}=={(s['p'],s['arm'],s['r'],s['i']) for s in seats if s['status']=='ok'},'lean audit jobs')
    workers=defaultdict(list)
    for w in workerrows:workers[w['pid']].append((w['begin'],w['end']))
    # Millisecond timestamp resolution may cause a zero-width interval.
    for times in workers.values():
        g=sorted(times)
        require(all(t[1]<=u[0] for t,u in zip(g,g[1:])),'worker overlap')
    codes=Counter(x['result']['http'] for x in seats)
    return dict(launch=process_start,first=t0,last=last,complete=end,total_s=span(process_start,end),wire_s=span(t0,last),
        prefix_wall_s=span(min(x['start'] for x in pr),max(x['verified'] for x in pr)),
        suffix_wall_s=span(min(x['start'] for x in suffix),max(x['verified'] for x in suffix)) if suffix else None,
        gateway_pause_s=repair_s,rounds=len(rounds),questions_peak=peak_q,requests_peak=peak,workers=len(workers),
        lean_peak=overlap([(x['begin'],x['end']) for x in workerrows if x['begin']!=x['end']]),
        attempts=len(seats),http=dict(codes),retry_requests=sum(s['attempt']>1 for s in seats),lean_jobs=len(workerrows),
        latency=stats([s['result']['latency_s'] for s in seats if s['status']=='ok']),
        round_wire=stats([x['https_s'] for x in rounds]),round_total=stats([x['total_s'] for x in rounds]),
        round_pr=stats([x['total_s'] for x in pr]),round_su=stats([x['total_s'] for x in suffix]),
        round_lean=stats([x['lean_s'] for x in rounds]),prefix=stats([x['active_seconds'] for x in apps if x['arm']=='prefix']),
        suffix=stats([x['seconds'] for x in apps if x['arm']!='prefix']),
        prefix_active=stats([x['active_seconds'] for x in apps if x['arm']=='prefix']),race_violations=0)
def run():
    stop=read(ROOT/'PROBE_CLOSED')
    require(stop['ledger']==fhash(LOG/'probe.sqlite') and stop['billing']==fhash(LOG/'cost.jsonl'),'close seal')
    db=sqlite3.connect((LOG/'probe.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    db.row_factory=sqlite3.Row
    require(db.execute('pragma integrity_check').fetchone()[0]=='ok' and not db.execute('pragma foreign_key_check').fetchall(),'SQLite integrity')
    payments=rows(LOG/'cost.jsonl')
    seats=[dict(x,result=json.loads(x['answer'])) for x in db.execute('select * from seats order by id')]
    ok=[x for x in seats if x['status']=='ok'];failed=[x for x in seats if x['status']=='failed']
    require(len(ok)+len(failed)==len(seats) and len(ok)==stop['valid'],'seat reconciliation')
    cash=verify_cash(db,payments,ok,failed);print('cash',cash)
    exposures=verify_waves(db,seats,payments);print('guard',exposures)
    units_table=account_windows(ok,payments,cash)
    print('per-block',units_table)
    timing=chronology(seats)
    print('timing',timing)
    put(AUDIT/'financial_audit.json',dict(cash=cash,guard=exposures,blocks=units_table,timing=timing))
    db.close()
if __name__=='__main__':run()
