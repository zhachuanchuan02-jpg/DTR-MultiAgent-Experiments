"""Analysis-only types. Does not import the dispatcher, credentials, or the online verifier."""
from base import *
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,accumulate
import csv,sqlite3,math,statistics,sys
ANA=ROOT/'analysis';FIG=ROOT/'figures'
S=(1,2,3,4)
ARMS=[f'{g}{k}' for g in ('on','off') for k in range(5)]
MID=[g+str(k) for g in ('on','off') for k in (1,2,3)]
DOMAIN={'alg':'代数与不等式','num':'数论','dis':'组合与离散','fun':'函数与分析'}
def core(a):return a.removeprefix('rep_')
def phase(a):return 'prefix' if a=='prefix' else 'repeat' if a.startswith('rep_') else 'main'
def selection():return read(DATA/'selection.json')
def dbopen():
    db=sqlite3.connect((LOG/'main.sqlite').as_uri()+'?mode=ro'+('&immutable=1' if not (LOG/'main.sqlite-wal').exists() else ''),uri=True)
    db.row_factory=sqlite3.Row
    return db
def block(p,a):return read(DATA/'blocks'/p/(a+'.json'))
def folder(p,a):return DATA/'rounds'/p/a
def table(path,ls,fields=None):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    it=iter(ls);first=next(it,None)
    with path.open('w',encoding='utf-8',newline='') as f:
        if first is not None or fields:
            w=csv.DictWriter(f,fieldnames=fields or list(first));w.writeheader()
            if first is not None:w.writerow(first)
            for x in it:w.writerow(x)
def csvrows(path):
    with Path(path).open(encoding='utf-8') as f:return list(csv.DictReader(f))
def dt(s):return datetime.datetime.fromisoformat(s)
def seconds(a,b):return (dt(b)-dt(a)).total_seconds()
def time_stats(v):
    values=sorted(v);n=len(values)
    if not n:return {'n':0,'sum':0,'mean':None,'p90':None,'median':None,'max':None}
    return dict(n=n,sum=round(float(sum(values)),8),mean=round(float(sum(values)/n),8),
            median=round(float(statistics.median(values)),8),p90=round(float(values[math.ceil(.9*n)-1]),8),max=round(float(values[-1]),8))
def all_experiments():
    for p in read(DATA/'plan.json')['body']['priority']:yield p,'prefix'
    m=selection()
    for key,items in [('main',m['selected']),('repeat',m['repeated'])]:
        for p in items:
            for a in m['allocation'][p][key]:yield p,a
def signal(fmt,*args):print(utctime(),fmt,*args,flush=True)
def ratio(a,b):return a/b if b else None
def events_by_index():
    for p,a in all_experiments():
        for e in block(p,a)['events']:yield (p,a,e['round'],e['seat']),e
