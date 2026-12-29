"""Shared serialization and schema only. No statistical estimators."""
from common import *
from fractions import Fraction as F
from decimal import Decimal,localcontext,ROUND_HALF_EVEN

def decimal12(x):
    with localcontext() as ctx:
        ctx.prec=100
        v=Decimal(x.numerator)/Decimal(x.denominator) if isinstance(x,F) else Decimal(str(x))
        out=v.quantize(Decimal('0.000000000001'),rounding=ROUND_HALF_EVEN)
        return format(out.copy_abs() if out==0 else out,'f')

def wire(x):
    if isinstance(x,(F,float,Decimal)):return decimal12(x)
    if isinstance(x,dict):return {str(k):wire(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):return [wire(v) for v in x]
    return x

def compare(a,b,path='',out=None):
    if out is None:out=[]
    if isinstance(a,dict) and isinstance(b,dict):
        for key in sorted(set(a)|set(b),key=str):
            p=path+'/'+str(key)
            if key not in a or key not in b:out.append(dict(path=p,missing='A' if key not in a else 'B'))
            else:compare(a[key],b[key],p,out)
    elif isinstance(a,(tuple,list)) and isinstance(b,(tuple,list)):
        if len(a)!=len(b):out.append(dict(path=path,countA=len(a),countB=len(b)))
        for i,(x,y) in enumerate(zip(a,b)):compare(x,y,path+'/'+str(i),out)
    else:
        va=wire(a);vb=wire(b)
        if type(va)!=type(vb) or va!=vb or (isinstance(a,F) and isinstance(b,F) and a!=b):
            out.append(dict(path=path,a=repr(a)[:240],b=repr(b)[:240],normalizedA=va,normalizedB=vb))
    return out

def redacted_input(data):
    # A compact primary/repeat arm table with no raw Lean text or private prompts.
    return [{k:r[k] for k in ('q','b','a','r','i','win','fact','role','usage','truncated','action','error','tactics','refs','visible','verified_at','started')}
            for r in data]
