"""Limited independent integer verification of pinned exports and accounting after the loss.
Old windows have SHA commitments. An aggregate account delta cannot be split into new seats.
"""
from recovery_barriers import *
from fractions import Fraction
OLD=ROOT/'work/pause_22312'
def index():
    require(fhash(ROOT/'SHA256SUMS')=='03b38cced2fa52f213b7fe8290a67e55496a034b920f084f13fd53bb92c7d893','unknown index')
    return {line.split('  ',1)[1]:line[:64] for line in (ROOT/'SHA256SUMS').read_text().splitlines()}
def receipts():
    idx=index()
    for f in ('calls.csv','windows.csv','chronology.csv','matrix.csv','arms.csv'):
        require(fhash(OLD/f)==idx['checkpoint_22214/analysis/'+f],'old table drift')
    require(fhash(ANA/'BillingAudit.json')==idx['analysis/BillingAudit.json'] and fhash(ANA/'calls.csv')==idx['analysis/calls.csv'],'old audit')
    a=read(ANA/'BillingAudit.json')['A'];seats=csvrows(ANA/'calls.csv')
    rec=sorted([r for r in seats if r['valid']=='1'],key=lambda r:(r['end'],int(r['id'])))
    require(len({int(x['id']) for x in seats})==len(seats)==22312,'attempt IDs')
    require(len({(x['p'],x['arm'],x['r'],x['seat']) for x in rec})==len(rec)==22214,'unique successes')
    freq=Counter(r['http'] for r in seats if r['valid']!='1')
    require(freq==a['counts']['http'],'status counts')
    require(len([r for r in seats if int(r['attempt'])>1])==a['counts']['retry_attempts'],'retry counts')
    stats=['uncached','cached','completion_tokens','reasoning_tokens','total_tokens']
    totals=[sum(int(r[k]) for r in rec) for k in stats]
    require(totals==a['counts']['token_totals'],'token totals')
    visible=[sum(int(r[k]) for r in rec) for k in ('cl100k_input','cl100k_output')]
    require(visible==a['counts']['visible'],'cl100k totals')
    weights=[]
    for row in rec:
        u,c,o,t,h=[int(row[k]) for k in stats]
        require(u+c==int(row['prompt_tokens']) and u+c+o==h and 0<=t<=o and int(row['nonreasoning_output'])==o-t and int(row['output_plus_reason_literal'])==o+t,'identity')
        weights.append(u*7026377+c*724626+o*18896265)
    windows=csvrows(OLD/'windows.csv')
    old=[dict(id=int(x['id']),first=int(x['first']),last=int(x['last']),inc=str(D(int(D(x['inc'])*10**12))/10**12)) for x in windows]
    dest=OUT/'reproduced_22214';dest.mkdir(exist_ok=True)
    table(dest/'windows_sql.csv',old)
    require(fhash(dest/'windows_sql.csv')==idx['checkpoint_22214/audit/windows_sql.csv'],'committed independent windows')
    n=int(windows[-1]['last']);q=round(Fraction(sum(weights[n:]),100))
    require(q==int(D(a['allocation']['tail_cny'])*10**10),'old allocation tail')
    price={};last=0
    for w in old+[dict(id=0,first=n+1,last=len(rec),inc=str(D(q)/10**10))]:
        lo=w['first']-1;hi=w['last']
        require(lo==last and lo<hi,'noncontiguous window')
        previous=0;denom=sum(weights[lo:hi])
        amt=int(D(w['inc'])*10**10)
        for k,total in enumerate(accumulate(weights[lo:hi]),lo):
            rounded=round(Fraction(amt*total,denom));delta=rounded-previous
            pair=[delta if w['id'] else 0,delta];r=rec[k]
            require([int(D(r[f])*10**10) for f in ('cash_cny','accrued_cny')]==pair,'allocation discrepancy')
            price[int(r['id'])]=pair;previous=rounded
        require(previous==amt,'loss to rounding')
        last=hi
    require(last==len(rec)==len(price) and sum(x[0] for x in price.values())==int(D(a['cash']['billed'])*10**10),'accounting')
    return rec,price,dict(attempts=len(seats),valid=len(rec),historic_windows=len(windows),export_field_differences=0,
        old_cash=a['cash']['billed'],historical_tail=str(D(q)/10**10),token_totals=totals,visible=visible,
        retry_attempts=a['counts']['retry_attempts'],failures=dict(freq),basis='authenticated CSV and allocation windows, no SQL backup')
def reconcile():
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'],'stop missing')
    rec,price,old=receipts()
    a=read(ANA/'BillingAudit.json')['A'];x=read(ROOT/'work/receipt_recovery/after_path_loss.json')
    start=read(EV/'main_reconciled.json');t=read(OUT/'interim_meter.json');u=read(OUT/'meter_after_worker.json')
    require(start==x['main'] and start['dc']==x['reconciled']['counts'],'17:27 counts')
    counter={k:x['counts'][k]-start['observed'][k]+v for k,v in start['dc'].items()}
    require(counter==t['project_counts']==u['project_counts'],'post-stop drift')
    require(x['balance']==t['remaining']==u['balance'] and x['used']==t['used']==u['used'],'new charges')
    cost=D(u['used'])-D(a['cash']['opening'])
    net=cost-D(a['cash']['carry'])
    require(D(a['cash']['balance'])-D(u['balance'])==net-D(a['cash']['billed']),'balance equation')
    require(counter['input_tokens']+counter['cache_read_tokens']+counter['output_tokens']==counter['total_tokens'],'provider token equation')
    require(counter['success_calls']+counter['failed_calls']==counter['total_calls'],'provider status equation')
    delta={k:counter[k]-start['dc'][k] for k in counter}
    unbound=counter['success_calls']-a['counts']['no_choice']-read(DR/'replay.json')['events']
    bound=read(DR/'replay.json')['events']
    require(start['n']==22471 and start['ok'] and start['dc']['success_calls']-start['n']==a['counts']['no_choice'],'old no-choice')
    require(unbound==10 and delta['success_calls']==11,'scope change')
    attach=[EV/'main_reconciled.json',EV/'transport_22491.json',EV/'transport_22573.json',ROOT/'work/receipt_recovery/after_path_loss.json',OUT/'interim_meter.json',OUT/'meter_after_worker.json']
    put(OUT/'FinancePartial.json',dict(gate=False,status='PARTIAL',historical=old,readings=[d['utc'] for d in (x,t,u)],account_delta=counter,old_no_choice=a['counts']['no_choice'],
        balance=u['balance'],increment=str(cost),main_net_increment=str(net),carry=a['cash']['carry'],post_22214=str(net-D(a['cash']['billed'])),
        last_pre_loss_verified=start['n'],subsequent_aggregate=delta,committed_seats=bound,
        conditional_if_no_new_empty=bound+unbound,unconfirmed_successes=unbound,uncommitted_seats=22720-bound,
        uncommitted_are_not_retry_authority=True,without_seat_exports=counter['total_tokens']-old['token_totals'][-1],
        original_response_check=False,final_settlement=False,evidence={str(p.relative_to(ROOT)):fhash(p) for p in attach}))
    print('Historic allocation check',old['valid'],old['historic_windows'],'balance',u['balance'],'net',net,'events',bound,'unbound',unbound)
if __name__=='__main__':reconcile()
