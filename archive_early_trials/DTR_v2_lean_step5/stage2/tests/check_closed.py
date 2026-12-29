"""Offline receipt and progress finalization for previously created immutable stop files."""
import sys
from closeout import *
if __name__=='__main__':
    sys.addaudithook(lambda event,args:require(not event.startswith('socket.'),'no network after closure'))
    c=read(CLOSED)
    assert c['closed'] and c['dispatch']=='disabled' and c==read(PRIOR/'STAGE2_CLOSED')
    assert all(fhash(ROOT/f)==digest for f,digest in c['pins'].items())
    tests=blocked()
    assert tests['attempts']==14 and tests['credentials_accessed']==tests['network_requests']==0
    path=A/'ClosedEntryTests.json'
    if not path.exists():
        put(path,tests,locked=True)
        spending.status(spending.readout(),len(rows(spending.LEDGER)),'STAGE2_CLOSED · 已关闸，待 Gate 2 评审')
    assert read(path)==tests
    print(tests)
