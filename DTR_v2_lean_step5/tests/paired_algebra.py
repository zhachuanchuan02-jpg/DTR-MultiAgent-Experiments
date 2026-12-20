"""Unit checks on the three Gate 1 k=2 diagnostic rows, never an effect test.
Exhaustive Boolean truth table is algebra, not a generated experiment.
"""
import itertools,json,sys
from pathlib import Path
R=Path(__file__).resolve().parents[1]
def contrast(z0,z4,mid,A):
    y0,y4,ym=map(max,(z0,z4,mid))
    b=max(z4[i] if i in A else z0[i] for i in range(4))
    r=ym*(1-y0)*(1-y4);l=max(y0,y4)*(1-ym)
    net=ym-b
    assert ym-max(y0,y4)==r-l
    assert r<=int(net==1)
    assert b==int(any(z4[i] and i in A or z0[i] and i not in A for i in range(4)))
    assert all(ym-e==(b-e)+net for e in [y0,y4])
    keep=sum(mid[i]-z0[i] for i in range(4) if i not in A)
    return dict(Y0=y0,Y2=ym,Y4=y4,R2=r,L2=l,B=b,combination_to_0=b-y0,combination_to_4=b-y4,net_change=net,keep_numerator=keep,keep_denominator=4-len(A))
def run(interim):
    if not __debug__:raise RuntimeError('assertions required')
    values=list(itertools.product((0,1),repeat=4))
    total=0
    for t in itertools.combinations(range(4),2):
        for a,b,c in itertools.product(values,repeat=3):
            contrast(a,b,c,set(t));total+=1
    assert total==6*16**3
    x=json.loads((R/'analysis/invariants.json').read_text());data=[]
    if not interim:assert len(x)==3
    for s in x:
        A={z-1 for z in s['reset']};v=s['seat_success']
        for g in ('on','off'):
            row=contrast(v[g+'0'],v[g+'4'],v[g+'2'],A)
            if g=='off':assert row['B']==max(s['synthetic'])
            data.append(dict(q=s['id'],communication=g,**row))
    if not interim:
        out=dict(scope='Gate 1 k=2 algebra diagnostic, no efficacy inference',unit_truth_rows=total,
            new_calls=0,observed_rows_only=data,checked=True)
        (R/'analysis/gate1_algebra.json').write_text(json.dumps(out,indent=2)+'\n')
    print('Boolean checks',total,'pilot rows',len(data))
if __name__=='__main__':run('--interim' in sys.argv)
