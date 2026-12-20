"""Validate every file in the prior published digest against its original bytes."""
from pathlib import Path
import hashlib, json
R=Path(__file__).resolve().parents[1];h=R/'history'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify():
    source=h/'SHA256SUMS'; n=0
    assert digest(source)=='7e1286c81b9327ed4183289772807999dec46b875058079329e5e579b4eb31c8'
    for line in source.read_text().splitlines():
        target,q=line.split('  ',1)
        p=(h if q=='PROGRESS.md' else R.parent)/q
        assert digest(p)==target,q
        n+=1
    assert n==916 and digest(h/'GATE1_CLOSED')==digest(R.parent/'GATE1_CLOSED')
    print('Gate 1 archive intact',n,'entries, using the prior archived PROGRESS.md')
if __name__=='__main__':verify()
