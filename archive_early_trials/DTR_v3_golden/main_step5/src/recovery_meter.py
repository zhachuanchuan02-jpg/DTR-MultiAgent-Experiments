"""Account-only. Distinguish high-water observations from a reconciled final invoice."""
from recovery_finance import *
def review(live=False):
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists() and not (LOG/'main.sqlite').exists(),'wrong scope')
    latest=read(OUT/'FinancePartial.json');baseline=read(EV/'baseline_check.json')
    require(fhash(EV/'baseline_check.json')==index()['evidence/baseline_check.json'],'baseline changed')
    original=read(ROOT/'work/receipt_recovery/after_path_loss.json');prior=read(EV/'main_reconciled.json')
    first=read(OUT/'meter_after_worker.json')
    delta={k:v-baseline[k] for k,v in original['counts'].items()}
    local={k:v+original['counts'][k]-prior['observed'][k] for k,v in prior['dc'].items()}
    require(delta==local==first['project_counts']==latest['account_delta'],'counter reconciliation')
    require(D(original['used'])-D(baseline['used'])==D(latest['increment']),'high-water amount mismatch')
    prior_cash=read(ANA/'BillingAudit.json')['A']['cash']
    require(D(prior_cash['billed'])+D(prior_cash['balance'])-D(original['balance'])==D(latest['main_net_increment']),'cash anchor mismatch')
    report=dict(status='PARTIAL',gate=False,counter_differences=0,accounting_difference='0.0000',historic_delta=delta,ledger_unavailable=True,
        source_sha256=[fhash(p) for p in (EV/'baseline_check.json',EV/'main_reconciled.json',ROOT/'work/receipt_recovery/after_path_loss.json',OUT/'meter_after_worker.json')])
    if live:
        import bill
        try:reading=bill.fetch()
        except Exception as exc:
            print('Account-only meter unavailable',type(exc).__name__);sys.exit(2)
        require(reading['currency']=='CNY' and D(reading['summary_total'])==D(baseline['summary_total']),'billing currency or face value')
        new={k:reading[k]-baseline[k] for k in delta}
        report.update(utc=reading['utc'],balance=str(D(reading['summary_total'])-D(reading['used'])),used=str(reading['used']),
            changed_counts={k:new[k]-delta[k] for k in delta if new[k]!=delta[k]},
            high_water_since_baseline=str(max(D(reading['used']),D(first['used']))-D(baseline['used'])),
            stable_cash=D(reading['used'])==D(first['used']),stable_counts=new==delta,
            final_reconciled=False)
        put(OUT/'LastMeterObservation.json',report)
        print('Account-only recheck',report['utc'],report['balance'],'unchanged:',report['stable_counts'],report['stable_cash'])
    else:
        put(OUT/'TwoAggregatePaths.json',report)
        print('Historical deltas consistent',len(delta),'aggregates only')
if __name__=='__main__':review('--account-only' in sys.argv)
