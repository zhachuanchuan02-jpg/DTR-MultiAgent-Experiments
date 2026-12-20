"""Robustness only. Neither a replacement invoice nor a claimed published tariff."""
from accounting import *
import numpy as np
def run():
    c=sqlite3.connect((LOG/'probe.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    w=list(csv.DictReader((AUDIT/'window_cuts.csv').open()))
    cases=c.execute("select p,arm,answer from seats where status='ok' order by end,id").fetchall()
    c.close()
    u=np.array([units(json.loads(t[2])['usage'])[:3] for t in cases])
    p=np.vstack([np.zeros(3),u.cumsum(axis=0)])
    cuts=np.array([int(v['incremental_cut']) for v in w])
    X=np.diff(p[np.r_[0,cuts]],axis=0)
    Y=np.array([float(z['delta']) for z in w])*1e6
    weights=np.linalg.lstsq(X,Y,rcond=None)[0]
    coeffs=[np.linalg.lstsq(np.delete(X,j,axis=0),np.delete(Y,j),rcond=None)[0] for j in range(len(w))]
    require(np.all(weights>0) and np.all(np.asarray(coeffs)>0),'degenerate price fit')
    tail=lambda rate:float(sum(u[cuts[-1]:]@rate)/1e6)
    # Test an alternative absolute cumulative allocation with the re-estimated historical ratios.
    newcuts=np.array([int(np.argmin(abs(p[:int(v['reported_successes'])+1]@weights-sum(Y[:i+1])))) for i,v in enumerate(w)])
    left=[tail(t) for t in coeffs]
    normalized=np.zeros(len(cases));prev=0
    for k,mass in zip(cuts,Y):
        z=u[prev:k]@weights
        normalized[prev:k]=mass*z/z.sum()/1e6
        prev=k
    normalized[prev:]=u[prev:]@weights/1e6
    groups=defaultdict(float)
    for (p1,a1,_),v in zip(cases,normalized):groups[p1,a1]+=float(v)
    result=dict(model='retrospective three positive usage weights, conditional on local completion order and estimated cuts',
        rates_per_million=weights.tolist(),independent_tariff=False,estimated_unposted=tail(weights),
        leave_one_increment_out_range=[min(left),max(left)],max_window_error_cny=float(np.max(abs(X@weights-Y)))/1e6,
        recalibrated_cumulative_cuts=newcuts.tolist(),agreements=int(sum(newcuts==cuts)),
        prefix=stats([v for (_,a),v in groups.items() if a=='prefix']),suffix=stats([v for (_,a),v in groups.items() if a!='prefix']))
    put(AUDIT/'price_sensitivity.json',result);print(result)
if __name__=='__main__':run()
