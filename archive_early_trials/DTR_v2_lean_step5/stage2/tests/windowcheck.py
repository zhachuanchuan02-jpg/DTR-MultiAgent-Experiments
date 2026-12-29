"""Independent cash roll-forward. No price fit; attribution is checked separately from CNY cash."""
import csv,sys,json,collections,math,datetime
from decimal import Decimal as N
from pathlib import Path
root=Path(__file__).resolve().parents[1];d=root/'analysis';log=root/'logs'
def loadtable(n):
    with (d/n).open()as f:return list(csv.DictReader(f))
def run():
    assert __debug__
    ledger=[json.loads(s)for s in (log/'billing.jsonl').read_text().splitlines()]
    batches={k['batch']:k for k in [json.loads(s)for s in (log/'batches.jsonl').read_text().splitlines()]}
    a=json.loads((d/'account.json').read_text())
    start=N(ledger[0]['used']);p=start;cash=[];sent0=ledger[0]['success_calls']
    for m in ledger:
        if N(m['used'])<=p:continue
        charge=N(m['used'])-p;p+=charge
        label=m['label'].split('.post')[0]
        if '.pre.'in label:label=label.split('.pre.')[0]
        if label.endswith('.pre'):label=label[:-4]
        before=(batches[label]['before']['success_calls']-sent0)if label in batches else -1
        cash.append((m['utc'],charge,m['success_calls']-sent0,before))
    assert cash[0][1]==N(a['previous_tail_charged'])and cash[0][3]==0
    opening=start+cash[0][1];cash=cash[1:]
    windows=loadtable('meter_windows.csv');calls=loadtable('calls.csv');arms=loadtable('cost_by_arm.csv')
    assert len(windows)==len(cash)
    advance=N(0);covered=0;anchors={0:N(0)};unresolved=[];flow=[]
    # Cash timing crosscheck. No fitted rates or amounts used for finding cut positions.
    # Locate the most recently completed wave at the posting observation and
    # independently use the count immediately before that wave.
    raw=sorted((json.loads(path.read_text()) for path in (log/'calls').glob('*/*/*.json')),key=lambda v:v['utc_end'])
    assert len(raw)==len(calls)and [r['request_sha']for r in raw]==[v['req_sha']for v in calls]
    last=0;timing=[]
    for x,(utc,incr,observed,prev)in zip(windows,cash):
        while last<len(raw) and raw[last]['utc_end']<=utc:last+=1
        assert last
        post_batch=raw[last-1]['batch']
        anchor=batches[post_batch]['before']['success_calls']-sent0
        assert anchor==int(x['to_call'])
        timing.append(dict(window=x['window'],latest_completed=post_batch,anchor=anchor,recorded_after=observed,
                           trigger='same wave'if anchor==prev else 'previous wave'))
        advance+=incr;end=int(x['to_call'])
        assert N(x['desk_cny'])==incr and N(x['cumulative_cny'])==advance
        assert int(x['from_call'])==covered+1 and x['posted_utc']==utc and int(x['observed_after'])==observed
        assert end>covered and end<=observed and prev==int(x['pre_count'])
        if end in (observed,prev):
            assert x['cut_basis']in ('pre','end')
            anchors[end]=advance
        else:
            assert x['cut_basis']=='fitted';unresolved.append(utc)
        assert abs(sum(N(row['cny'])for row in calls[covered:end])-incr)<N('.000001')
        flow.append((covered,end,incr))
        covered=end
    assert advance==p-opening==N(str(a['confirmed_cny']))
    assert len(calls)==12*len(arms)and len(calls)-covered==a['pending_calls']
    slack=sum(N(r['cny'])for r in calls[covered:]);assert abs(slack-N(str(a['estimated_tail'])))<N('.000001')
    total=N(0);aligned=0;tok=collections.Counter()
    for k,arm in enumerate(arms):
        left=12*k;right=left+12
        assert left+1==int(arm['start_call'])and right==int(arm['end_call'])
        sample=calls[left:right]
        assert all((v['q'],v['arm'])==(arm['q'],arm['arm'])for v in sample)
        amount=N(arm['amount_cny']);total+=amount
        assert abs(sum(N(t['cny'])for t in sample)-amount)<N('.000001')
        direct=left in anchors and right in anchors
        assert direct==(arm['basis']=='boundary aligned')
        if direct:
            aligned+=1;assert anchors[right]-anchors[left]==amount
        low=sum(c for a0,b,c in flow if a0>=left and b<=right)
        high=sum(c for a0,b,c in flow if a0<right and b>left)+N('.85')*max(0,right-max(covered,left))
        assert low<=amount<=high and N(arm['min_window_cny'])==low and N(arm['max_window_cny'])==high
        for field,key in [('input','input_tokens'),('cache','cache_read_tokens'),('output','output_tokens'),('tokens','total_tokens'),('reasoning','reasoning_tokens')]:
            tok[key]+=int(arm[field]);assert int(arm[field])==sum(int(s[field])for s in sample)
    assert tok==a['tokens'] and aligned==a['aligned_arms']
    assert abs(advance+slack-total)<N('.00001')and abs(total-N(str(a['stage_including_tail'])))<N('.00001')
    out=d/'timing_crosscheck.csv'
    with out.open('w',newline='')as f:
        writer=csv.DictWriter(f,fieldnames=list(timing[0]));writer.writeheader();writer.writerows(timing)
    r=dict(ok=True,timing_matches=len(timing),timing_mismatches=0,observed_windows=len(windows),confirmed_cny=str(advance),aligned_arms=aligned,pending_calls=len(calls)-covered,
        fitted_boundaries=len(unresolved),checked_calls=len(calls),checked_arms=len(arms),cash_differences=0,token_differences=0)
    (d/'MeterRecheck.json').write_text(json.dumps(r,sort_keys=True)+'\n');print('cash-window crosscheck',r)
if __name__=='__main__':run()
