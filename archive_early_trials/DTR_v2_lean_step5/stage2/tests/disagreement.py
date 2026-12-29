"""End-to-end comparison of every stored outcome and derived statistic; fail before reporting."""
from design import *
from tables import table,write_csv
import subprocess,sys,math
from collections import Counter
def check():
    count=Counter();diff=[];maximum=0
    def same(a,b,path,domain):
        nonlocal maximum
        if isinstance(a,dict) and isinstance(b,dict):
            if set(a)!=set(b):diff.append(path+'/keys')
            for k in a.keys()&b.keys():same(a[k],b[k],path+'/'+k,domain)
        elif isinstance(a,list) and isinstance(b,list):
            if len(a)!=len(b):diff.append(path+'/size')
            for i,(x,y)in enumerate(zip(a,b)):same(x,y,path+'/'+str(i),domain)
        else:
            count[domain]+=1
            if type(a)in [float,int]and type(b)in [float,int]:
                maximum=max(maximum,abs(a-b))
                if not (math.isfinite(a)and math.isfinite(b)and round(a,11)==round(b,11)):diff.append(path)
            elif a!=b:diff.append(path)
    raw=read(A/'event_score.json');verified=read(A/'receipt_score.json')
    for key in raw:same(raw[key],verified[key],key,key)
    first=read(A/'event_use.json');second=read(A/'receipt_use.json')
    for key in first:same(first[key],second[key],key,key)
    s1=read(A/'statistics_a.json');s2=read(A/'statistics_b.json')
    same(s1,s2,'effects','aggregate')
    for f,g in [('decomposition','decomposition_b'),('resampling','resampling_b')]:
        def order(k):return k['q'],k['arm']
        aa=[{k:(v if k in ('q','arm')else int(v)) for k,v in x.items()}for x in table(A/(f+'.csv'))]
        bb=read(A/(g+'.json'))
        same(sorted(aa,key=order),sorted(bb,key=order),f,f)
    assert read(A/'Stage2Audit.json')['expected']==len(raw['links'])
    z=dict(ok=not diff,disagreements=len(diff),fields=dict(count),comparison_decimals=11,largest_abs_difference=maximum,
        observations=len(raw['runs']),seat_records=len(raw['seats']),graph_nodes=len(raw['links']),measures=len(s1['dist']),ci_draws=s1['boot'],
        divergent_paths=diff[:100],sha256={k:fhash(A/k)for k in ('event_score.json','receipt_score.json','Stage2Audit.json','statistics_a.json','statistics_b.json','event_use.json','receipt_use.json','decomposition.csv','resampling.csv')})
    put(A/'DualStatistics.json',z)
    print('dual recomputation',sum(count.values()),'fields',len(diff),'disagreements',maximum,'max absolute roundoff')
    require(z['ok'],'resolve review differences')
def run(*parts):
    for part in parts:subprocess.run([sys.executable,'-B',*part.split()],cwd=ROOT,check=True)
def main():
    assert __debug__ and STOP.exists()and read(ROOT/'checks/close.json')['ok']
    assert read(A/'Stage2Audit.json')['ok']
    run('src/events.py','tests/from_receipts.py')
    assert read(A/'event_score.json')==read(A/'receipt_score.json')
    if '--prepare'in sys.argv:
        run('src/reuse.py --view')
        return
    run('src/reuse.py','tests/receipt_reuse.py','src/paired.py','tests/recompute.py')
    check()
if __name__=='__main__':main()
