"""Independent billing path A. JSONL, per-response arithmetic, forward high-water."""
from common import *
from decimal import ROUND_CEILING
import bisect
KEYS=['input_tokens','cache_read_tokens','output_tokens','reasoning_tokens','total_tokens']
def counters(u):
    hit=u.get('cached_tokens',u.get('prompt_cache_hit_tokens',u.get('cache_read_input_tokens',0)))
    v=[u['prompt_tokens']-hit,hit,u['completion_tokens'],u.get('reasoning_tokens',0),u['total_tokens']]
    require(min(v)>=0 and v[0]+v[1]+v[2]==v[-1] and v[3]<=v[2]<=4096,'token relation')
    return v
def model(v):return D(v[0]*7026377+v[1]*724626+v[2]*18896265)/10**12
def cashpath(b):
    require(all(x['idx']==j and x['currency']=='CNY' and x['summary_total']==b[0]['summary_total'] for j,x in enumerate(b,1)),'meter format')
    z=b[0];high=[];begin=initial=D(z['used']);early=initial
    for r in b:
        high.append(max(initial,D(r['used'])));initial=high[-1]
        if all(r[k]==z[k] for k in KEYS+['success_calls','failed_calls','total_calls']):early=max(early,D(r['used']))
    return high,dict(opening=str(begin),peak=str(high[-1]),all_increment=str(high[-1]-begin),carry=str(early-begin),
           billed=str(high[-1]-early),balance=str(D(z['summary_total'])-high[-1]),readings=len(b),
           rollbacks=sum(D(x['used'])<D(y['used']) for x,y in zip(b[1:],b)))
def readseats(db):
    good=[];refused=[]
    for z in db.execute('select id,p,arm,r,i,attempt,wave,reqsha,status,begin,end,answer,response_sha,hold_u from seats order by id'):
        y=json.loads(z['answer'])
        require(y['request_sha']==z['reqsha'] and sha(y)==z['response_sha'] and y['utc_end']==z['end'],'binding')
        c=dict(id=z['id'],phase=phase(z['arm']),p=z['p'],arm=z['arm'],r=z['r'],seat=z['i'],attempt=z['attempt'],wave=z['wave'],http=y['http'],
           start=y['utc_start'],end=z['end'],latency_s=y['latency_s'],cl100k_input=y['local_input'],cl100k_output=y['local_output'],
           request_sha=z['reqsha'],response_sha=z['response_sha'],hold_u=z['hold_u'],finish=y.get('finish',''),valid=int(y['valid']))
        if y['valid']:
            require(z['status']=='ok' and y['model']=='step-5','model or execution')
            v=counters(y['usage'])
            c.update(prompt_tokens=v[0]+v[1],uncached=v[0],cached=v[1],completion_tokens=v[2],reasoning_tokens=v[3],total_tokens=v[4],nonreasoning_output=v[2]-v[3],
               output_plus_reason_literal=v[2]+v[3],v2_weight=model(v))
            good.append(c)
        else:
            require(z['status']=='failed','unclear failure')
            c.update(reason=y['failure'])
            refused.append(c)
    return good,refused
def checkcounts(m,good,failed):
    end=m[-1];start=m[0]
    c=[sum(x[k] for x in good) for k in ['uncached','cached','completion_tokens','reasoning_tokens','total_tokens']]
    want=[end[k]-start[k] for k in KEYS]
    ok=end['success_calls']-start['success_calls'];bad=end['failed_calls']-start['failed_calls']
    f=Counter(t['http'] for t in failed)
    empty=sum(x['reason']=='IndexError' and x['http']==0 for x in failed)
    require(c==want and ok==len(good)+empty,'server usage mismatch')
    require(end['total_calls']-start['total_calls']==ok+bad and 0<=len(failed)-empty-bad<=f[429]+f[0]-empty,'gateway mismatch')
    return dict(successes=ok-empty,provider_successes=ok,no_choice=empty,provider_failures=bad,local_failures=len(failed),token_totals=c,
           missing_in_provider=len(failed)-empty-bad,http=dict(f),visible=[sum(t['cl100k_input'] for t in good),sum(t['cl100k_output'] for t in good)],
           retry_attempts=sum(t['attempt']>1 for t in good+failed),unknown_attempts=f[0]-empty)
def verifyguard(db,rows_all,b,h):
    by=defaultdict(list)
    for x in rows_all:by[x['wave']].append(x)
    live_candidates=[];peakh=peakt=0;completed=0;wcount=0;earliest={}
    for r in db.execute('select id,request from seats order by id'):
        m=json.loads(r['request']);n=300+sum(len(t['content'].encode()) for t in m['messages'])
        require(n<=30000,'wire bound')
        earliest[r['id']]=105000 if n<=11000 else max(105000,((8*n+20*4096)*105+99)//100)
    for w in db.execute('select * from waves order by id'):
        wcount+=1;g=by[w['id']];at=w['meter_id']-1;after=w['after_meter']
        require(after and after>w['meter_id'] and b[at]['utc']<=w['utc']<=min(x['start'] for x in g),'billing deadline')
        require(b[after-1]['utc']>=max(x['end'] for x in g),'return meter')
        require(all((x['p'],x['arm'],x['r'],x['attempt'])==(w['p'],w['arm'],w['r'],w['try']) and x['hold_u']==earliest[x['id']] for x in g),'attempt reservation')
        require(len(g)==len({x['seat'] for x in g}) and (len(g)==4 or w['try']>1),'seat mismatch')
        live_candidates=[x for x in live_candidates if x['end']>w['utc']]
        require(w['held_u']>=sum(x['hold_u'] for x in live_candidates),'lost reservation')
        hi=h[at]-h[0];server_cost=model([b[at][k]-b[0][k] for k in KEYS])
        minimum=hi+max(D(0),server_cost-hi)*D('1.30')+D('.10')
        require(int(hi*10**6)==w['high_u'] and w['accrual_u']>=int((minimum*10**6).to_integral_value(rounding=ROUND_CEILING)),'understated exposure')
        require(sum(x['hold_u'] for x in g)==w['add_u'] and w['held_u']+w['add_u']+w['accrual_u']==w['exposure_u']<2000*10**6,'guard')
        require(D(b[0]['summary_total'])-h[0]-D(w['exposure_u'])/10**6>=2400,'holdout floor')
        peakh=max(peakh,w['held_u']+w['add_u']);peakt=max(peakt,w['exposure_u'])
        completed+=len(g);live_candidates+=g
    require(completed==len(rows_all),'unmetered send')
    return dict(waves=wcount,maximum_hold=peakh/1e6,maximum_exposure=peakt/1e6,outside_gate=0)
def allocate(b,cash,good,failed):
    # All actual increments are distributed without rounding loss in 10^-10 CNY.
    # Starting unit weights are from the closed v2 measurements. Estimate the last
    # unposted portion from the last increments and responses, never bill it twice.
    ordered=sorted(good,key=lambda x:(x['end'],x['id']));w=[x['v2_weight'] for x in ordered]
    cum=[D(0)]+list(accumulate(w));scale=D(10)**10
    ignored=sorted(x['end'] for x in failed if x['reason']=='IndexError' and x['http']==0)
    start=b[0];initial=D(cash['opening'])+D(cash['carry']);peak=initial
    knots=[]
    for x in b:
        v=D(x['used'])
        if v>peak:
            knots.append(dict(id=x['idx'],n=x['success_calls']-start['success_calls']-bisect.bisect_right(ignored,x['utc']),inc=v-peak,total=v-initial,utc=x['utc']))
            peak=v
    require(knots,'no paid windows')
    # Anchor by the running ratio in cents per weighted token across the local
    # completion timeline. Recompute boundaries under absolute and incremental fits.
    previous=0;cuts=[];coef=D(1);least=0
    for i,z in enumerate(knots):
        hi=min(len(good),z['n'])
        # Aggregate simultaneous cash increments with identical counter positions.
        if hi<=previous:
            require(cuts,'meter advance before first success')
            cuts[-1]['inc']+=z['inc'];cuts[-1]['total']=z['total'];cuts[-1]['id']=z['id'];continue
        expected=cum[previous]+z['inc']/coef
        def close(goal):
            j=bisect.bisect_left(cum,goal,previous+1,hi+1)
            options=[a for a in (j-1,j) if previous<a<=hi]
            return min(options,key=lambda k:abs(cum[k]-goal))
        step=close(expected);alt=close(z['total']/coef)
        # Anchor all windows to total posted money and the fixed pre-run unit weights.
        k=alt
        weight=cum[k]-cum[previous]
        cuts.append(dict(z,first=previous+1,last=k,cut_incremental=step,cut_absolute=alt,
                   residual=abs(z['inc']-coef*weight),mass=weight,scale=coef))
        previous=k
        # No adaptive rate recalibration. Rounding near one posting boundary
        # must not shift hundreds of later receipts or create an artificial tail.
    def distribute(a,b,amount,index,posted):
        den=cum[b]-cum[a]
        require(den>0,'cost weight')
        units=int((amount*scale).to_integral_value())
        old=0
        for t in range(a,b):
            part=int((units*(cum[t+1]-cum[a])/den).to_integral_value())
            x=ordered[t];x['cost_window']=index
            x['cash_cny']=D(part-old)/scale if posted else D(0)
            x['accrued_cny']=D(part-old)/scale;x['pending_est_cny']=x['accrued_cny']-x['cash_cny']
            old=part
        require(old==units,'allocation rounding')
    for z in cuts:distribute(z['first']-1,z['last'],z['inc'],z['id'],True)
    if previous<len(ordered):distribute(previous,len(ordered),(cum[-1]-cum[previous])*coef,0,False)
    total=sum(x['cash_cny'] for x in ordered);estimate=sum(x['accrued_cny'] for x in ordered)
    require(total==D(cash['billed']),'nonzero CNY allocation difference')
    for x in failed:x.update(cost_window=None,cash_cny=D(0),accrued_cny=D(0),pending_est_cny=D(0))
    seats=sorted(ordered+failed,key=lambda x:x['id'])
    for x in seats:
        x['provider_outcome']='effective' if x['valid'] else 'no_choice' if x['reason']=='IndexError' else 'http_failure' if x['http'] else 'transport_failure'
        x['counter_zero_verified']=int(x['provider_outcome']=='no_choice')
    table(ANA/'calls.csv',seats,list(ordered[0])+['reason'])
    table(ANA/'retries.csv',failed)
    table(ANA/'windows.csv',cuts)
    return dict(bill=str(total),weight_total=str(cum[-1]),all_accrued=str(estimate),tail_calls=len(good)-previous,tail_cny=str(estimate-total),
        windows=len(cuts),ambiguous_cuts=sum(x['cut_absolute']!=x['cut_incremental'] for x in cuts),worst_residual=str(max(x['residual'] for x in cuts)),
        remaining=str(D(cash['balance'])-max(D(0),estimate-total,cum[-1]-total)),cash_allocation_diff=0)
def run():
    seal=read(EV/'settled.json');require(seal['ledger']==fhash(LOG/'main.sqlite') and seal['meters']==fhash(LOG/'cost.jsonl'),'settlement drift')
    db=dbopen();b=rows(LOG/'cost.jsonl')
    highs,cash=cashpath(b);good,failed=readseats(db)
    counts=checkcounts(b,good,failed)
    guard=verifyguard(db,good+failed,b,highs)
    alloc=allocate(b,cash,good,failed)
    info=dict(cash=cash,counts=counts,guard=guard,allocation=alloc)
    put(AUDIT/'ledgerA.json',info);db.close()
    signal('cash A',info)
if __name__=='__main__':run()
