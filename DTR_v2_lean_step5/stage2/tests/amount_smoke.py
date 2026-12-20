"""Test the offline estimator with a complete leading sequence of actual prefixes."""
from design import *
import sys,ledger,counterbook,tempfile,shutil,amounts,meter
def test(n):
    ordered=read(D/'running_order.json')[:n];ids={x['id']for x in ordered}
    b=[v for v in rows(LOG/'batches.jsonl')if v['q'] in ids and v['arm']=='prefix']
    assert len(ids)==n
    with tempfile.TemporaryDirectory(dir=ROOT/'qa')as here:
        path=Path(here)
        f=path/'logs';f.mkdir()
        ledger.FLIGHT=f/'transmissions';ledger.FLIGHT.mkdir()
        ledger.STEP=f/'calls';ledger.FAIL=f/'failures.jsonl'
        ledger.LEDGER=f/'batches.jsonl';ledger.BILLS=f/'billing.jsonl'
        counterbook.L=f
        if (LOG/'client_only').exists():shutil.copytree(LOG/'client_only',f/'client_only')
        for j in ids:shutil.copytree(LOG/'calls'/j/'prefix',f/'calls'/j/'prefix')
        for x in b:
            append(ledger.LEDGER,x);shutil.copyfile(LOG/'transmissions'/(x['batch']+'.json'),ledger.FLIGHT/(x['batch']+'.json'))
        for x in rows(LOG/'billing.jsonl'):
            append(ledger.BILLS,x)
            if x==b[-1]['after']:break
        if (LOG/'failures.jsonl').exists():
            for x in rows(LOG/'failures.jsonl'):
                if x['batch'].split('.')[0]in ids and '.prefix.'in x['batch']:append(ledger.FAIL,x)
        a=ledger.audit();c=counterbook.tally();assert a==c
        put(path/'checks/FinalAccount.json',dict(ok=True,forward=a,reverse=c,differences=0))
        amounts.ROOT=path;meter.LOG=amounts.LOG=f;amounts.A=path/'analysis'
        z=amounts.settlement()
        import windowcheck
        windowcheck.d=path/'analysis';windowcheck.log=f;windowcheck.run()
        print('tested windows',z['windows'],'counter-correlated',z['meter_corroborated'],'unstable',z['unstable_cuts'])
if __name__=='__main__':test(int(sys.argv[1]))
