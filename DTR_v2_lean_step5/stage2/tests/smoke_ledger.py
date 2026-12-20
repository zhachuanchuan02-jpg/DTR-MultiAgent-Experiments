"""Test both ledgers on the same first completed prefix while the next prefix is in flight."""
from design import *
import ledger,counterbook,tempfile,shutil
def smoke():
    original=rows(LOG/'batches.jsonl');b=[v for v in original if v['q']=='M101'and v['arm']=='prefix']
    root=ROOT/'qa'
    with tempfile.TemporaryDirectory(dir=root)as d:
        f=Path(d);counterbook.L=f
        ledger.FLIGHT=f/'transmissions';ledger.FLIGHT.mkdir()
        ledger.STEP=f/'calls';ledger.FAIL=f/'failures.jsonl'
        ledger.LEDGER=f/'batches.jsonl';ledger.BILLS=f/'billing.jsonl'
        shutil.copytree(LOG/'calls/M101/prefix',f/'calls/M101/prefix')
        for x in b:
            append(ledger.LEDGER,x);shutil.copyfile(LOG/'transmissions'/(x['batch']+'.json'),ledger.FLIGHT/(x['batch']+'.json'))
        for x in rows(LOG/'billing.jsonl'):
            append(ledger.BILLS,x)
            if x==b[-1]['after']:break
        if (LOG/'failures.jsonl').exists():
            for x in rows(LOG/'failures.jsonl'):
                if x['batch'].startswith('M101.prefix'):append(ledger.FAIL,x)
        left=ledger.audit();right=counterbook.tally()
        assert left==right
        print('ledgers agree',left['valid'],left['cash'],left['tokens'])
if __name__=='__main__':smoke()
