"""Gate 1.5 only. Cash high-water, provider token counters and in-flight exposure.
No new experiment if costs or successful responses cannot be reconciled.
"""
from common import *
from decimal import Decimal as D
BASE=D('109.5799'); OPEN=D('121.1912')
MAX=D('20')
SOFT=D('18.5')
BOTH=D('35')
GATE=ROOT.parent/'GATE1_5_CLOSED'
OLD=ROOT.parent/'GATE1_CLOSED'
LOG=ROOT/'logs'
STEP=LOG/'calls'
ARMS=('prefix','on0','on2','on4','off0','off2','off4')
class BudgetStop(Exception): pass
def allowed():
    require(OLD.exists() and fhash(OLD)==fhash(ROOT/'history/GATE1_CLOSED') and read(OLD)['closed'],'G1 lock mismatch')
    require(not GATE.exists(),'Gate 1.5 closed')
def upper(p):
    require(p['model']=='step-5' and p['max_tokens']==4096 and p['reasoning_effort']=='low' and p['temperature']==.2,'option drift')
    size=256+sum(len(v['content'].encode()) for v in p['messages'])
    require(size<=18000,'request longer than allowed')
    return max(D('.55'),(D(20)*size+D(60)*4096)/1000000)
def inspect(bills):
    start=bills[0];now=bills[-1]
    require(start['label']=='Gate1_5_start' and D(start['used'])==OPEN,'wrong initial amount')
    peak=max(D(x['used']) for x in bills)
    require(all(D(x['used'])-OPEN==D(x['delta']) and x['currency']=='CNY' for x in bills),'meter mismatch')
    dc={k:now[k]-start[k] for k in ('input_tokens','cache_read_tokens','output_tokens','success_calls','total_calls','failed_calls')}
    require(min(dc.values())>=0 and D(now['used'])>=OPEN,'meter fell below baseline')
    require(dc['total_calls']==dc['success_calls']+dc['failed_calls'],'request count mismatch')
    # Gate 1 last four: 2116 fresh, 3072 cached and 2622 generated tokens.
    # Assessed high-water includes their delayed payment until further evidence.
    f,c,o=dc['input_tokens']+2116,dc['cache_read_tokens']+3072,dc['output_tokens']+2622
    est=(D('7.008627')*f+D('.676834')*c+D('18.914428')*o)/1000000
    high=peak-OPEN
    require(high<=est*D('1.10')+D('.01'),'price or unrelated billing change; stop')
    # Reserve ~3x token spend for estimated arrears plus a window error allowance.
    # Independently bound cumulative token spend at elevated stress prices.
    delayed=max(D(0),est-high)+D('.01')
    exposure=max(high+delayed*D('3.2'), (D('8.25')*f+D('1.2')*c+D('22')*o)/1000000)
    return dict(high=high,estimate=est,exposure=exposure,project=peak-BASE,dc=dc)
def next_ok(st,incoming,new=False):
    add=sum(map(upper,incoming),D(0))
    if st['high']>=SOFT or st['estimate']>=SOFT:raise BudgetStop('soft cumulative ceiling')
    if new and max(st['high'],st['estimate'])+D('.92')>=SOFT:raise BudgetStop('branch allowance')
    if st['exposure']+add>MAX or OPEN-BASE+st['exposure']+add>BOTH:raise BudgetStop('inflight reservation')
    if st['project']+add>BOTH:raise BudgetStop('project ceiling')
def check_ledger(before,payloads,new=False):
    allowed()
    bills=rows(LOG/'billing.jsonl')
    require(before==bills[-1],'not last reading')
    st=inspect(bills)
    known=len(list(STEP.glob('*/*/*.json')))
    failures=rows(LOG/'failed.jsonl') if (LOG/'failed.jsonl').exists() else []
    require(st['dc']['success_calls']==known and st['dc']['failed_calls']==len(failures),'unmatched requests')
    require(known+len(payloads)<=384,'pilot quota')
    next_ok(st,payloads,new)
    append(LOG/'reservations.jsonl',dict(utc=utctime(),label=before['label'],high=str(st['high']),total_high=str(st['project']),
        estimate=str(st['estimate']),exposure=str(st['exposure']),inflight=str(sum(map(upper,payloads))),new=new))
def arm_order(q):
    return sorted(ARMS[1:],key=lambda a:sha(['G15-order-v1',q,a]))
