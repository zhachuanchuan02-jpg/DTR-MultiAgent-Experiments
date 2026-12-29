from run import *
from math import sqrt
def wilson(n,N):
    z=1.96
    p=n/N
    c=(p+z*z/(2*N))/(1+z*z/N)
    r=z*sqrt(p*(1-p)/N+z*z/(4*N*N))/(1+z*z/N)
    return c-r,c+r
def scenario(prefix):
    hist=read(ROOT/'historical.json')
    size=collections.Counter(x['source'] for x in loadqs('candidate_pool'))
    rates={};ref={};cap={};lo={}
    for s in SOURCES:
        n=sum(not q['solved'] for q in prefix if q['source']==s)
        rates[s]=n/12
        lo[s]=wilson(n,12)[0]
        group=[q for q in hist if q['source']==s]
        ref[s]=sum(not q['solved'] for q in group)/len(group)
        cap[s]=int(size[s]*lo[s])
    def score(entry):
        proxy=sum(ref[s]*entry[s] for s in SOURCES)/150
        cost=sum(entry[s]/rates[s] for s in SOURCES if entry[s])
        short=sum(max(0,entry[s]-cap[s]) for s in SOURCES)
        return (short,abs(proxy-.4),cost)
    options=[]
    for m in range(int(size[SOURCES[1]]*rates[SOURCES[1]])+1):
        for p in range(int(size[SOURCES[0]]*rates[SOURCES[0]])+1):
            e=dict(zip(SOURCES,(p,m,150-m-p)))
            if e[SOURCES[2]]<=size[SOURCES[2]]*rates[SOURCES[2]]:options.append(e)
    if not options:return None
    entry=min(options,key=score)
    return dict(entry=entry,proxy=sum(ref[s]*entry[s] for s in SOURCES)/150,screen=score(entry)[2],capacity=size,low_counts=cap,rates=rates,ref=ref)
