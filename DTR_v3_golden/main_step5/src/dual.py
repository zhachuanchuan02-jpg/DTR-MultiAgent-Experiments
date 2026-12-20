"""Final independent exact comparison. No floating-point tolerance or rounding."""
from common import *
def compare(a,b,path='',t=None,diff=None):
    if t is None:t=Counter()
    if diff is None:diff=[]
    if isinstance(a,dict) and isinstance(b,dict):
        for k in sorted(set(a)|set(b)):
            if k not in a or k not in b:diff.append((path+'/'+k,'key missing'))
            else:compare(a[k],b[k],path+'/'+k,t,diff)
    elif isinstance(a,list) and isinstance(b,list):
        if len(a)!=len(b):diff.append((path,'length mismatch'))
        for j,(s,u) in enumerate(zip(a,b)):compare(s,u,path+'/'+str(j),t,diff)
    else:
        t[path.split('/')[1]]+=1
        if a!=b or any(isinstance(v,float) and not math.isfinite(v) for v in (a,b)):diff.append((path,a,b))
    return dict(t),diff
def run():
    files={};d=[];totals={}
    for name in ('stats','knowledge'):
        paths=[AUDIT/(name+t+'.json') for t in 'AB']
        files.update({p.name:fhash(p) for p in paths})
        x,y=map(read,paths)
        t,errors=compare(x,y)
        totals[name]=t;d.extend(errors)
    if d:
        put(AUDIT/'dual_diagnostics.json',d)
        for z in d[:15]:print(str(z)[:160])
        raise ValueError('statistical differences '+str(len(d)))
    main=read(AUDIT/'statsA.json');sel=selection()
    require(main['n']==len(sel['selected']) and main['repeat_n']==len(sel['repeated']),'selection')
    billing=read(ANA/'BillingAudit.json');require(billing['status']=='PASS','unreconciled')
    micro=read(AUDIT/'knowledge_micro.json')
    resources=read(ANA/'Resources.json');require(resources['status']=='PASS','resource path')
    f=['rounds','arms','curves','equal_tokens','decomposition','mechanism','gamma','strategy','knowledge','knowledge_opportunities','cross_seat_dependencies','flip','matrix','seats']
    docs={n+'.csv':fhash(ANA/(n+'.csv')) for n in f}
    count=sum(sum(t.values()) for t in totals.values())
    put(ANA/'DualStatistics.json',dict(status='PASS',differences=0,tolerance=0,scalar_counts=totals,scalar_comparisons=count,
        component_hashes=files,ledgers=docs,knowledge_micro=micro,resources=resources,bootstrap=dict(draws=20000,method='paired family percentile; centered 2-sided; plus-one; Holm(6)',seed=20261215),
        main=main,knowledge=x))
    signal('statistics cross-check PASS',count,'scalar values')
if __name__=='__main__':run()
