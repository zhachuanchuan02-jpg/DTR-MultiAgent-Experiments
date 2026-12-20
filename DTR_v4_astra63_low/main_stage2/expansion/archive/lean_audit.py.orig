"""L3 audit. Raw text is reparsed; the old verdict only chooses the audit strata."""
from common import *
from collections import Counter,defaultdict
from replay import parse_again,affected
from verifier import category,AX
from protocol import suspicious,smoke_ok
import concurrent.futures as cf

def clean_verdict(w,job,kinds):
    q,req,rc,old,prev,event=job
    d=parse_again(rc['text'])
    i=req[1]['seat'];r=req[1]['round']
    visible=dict(req[2]);fid=f'L{r}{i}'
    results={}
    # Even a full-only job constructs its own same-seat evidence.
    if d['fact'] and d['justify']:
        if suspicious(d['fact']):
            side=dict(ok=False,error='withheld label')
        elif ''.join(q['goal'].split())==''.join(d['fact'].split()):
            side=dict(ok=False,error='identical to target')
        else:
            side=w.verify(q,d['justify'],visible,side=(fid,d['fact']))
        side.pop('seconds',None)
        results['lemma']=side
        if side['ok']:
            visible[fid]=dict(id=fid,items=side['items'],decl_sha=q['decl_sha'])
    if 'full' in kinds:
        full=w.verify(q,d['proof'],visible) if d['proof'] else dict(ok=False,error='no PROOF submitted')
        full.pop('seconds',None)
        results['full']=full
    return results

def audit_lean(e,jobs,workers):
    groups=defaultdict(list)
    selected=defaultdict(set);population=Counter()
    jobmap={}
    reasons={};extra=Counter()
    for job in jobs:
        q,req,rc,_,_,row=job
        k=rc['key'];jobmap[k]=job
        m=req[1];logical=e.ledger.requests[k]['identity']['logical']
        for kind in ('lemma','full'):
            old=row[kind]
            if old is None:continue
            population[kind]+=1
            why=category(old)
            wave=e.ledger.requests[k]['policy']['phase']
            stratum=(kind,wave,m['arm'],why)
            if old['ok']:reason='all successes'
            elif kind=='full' and m['block']=='prefix':reason='all prefix decisions'
            elif why in ('resource','syntax','policy','kernel') or not row['five_tag'] or row['quarantined']:
                reason='mandatory review'
            else:reason=None
            if reason:
                selected[k].add(kind)
                reasons[(k,kind)]=reason
            if not old['ok']:
                groups[stratum].append((H('negative',logical,kind),k))
    strata=[]
    for (kind,wave,arm,err),pairs in sorted(groups.items()):
        order=sorted(pairs)
        take=(len(order)+9)//10
        for _,k in order[:take]:
            selected[k].add(kind)
            reasons.setdefault((k,kind),'H negative')
        strata.append(dict(kind=kind,wave=wave,arm=arm,error=err,n=len(pairs),minimum=take,
            selected=[k for _,k in order if kind in selected[k]]))
    results=defaultdict(dict)
    different=[];entries=[];smokes=0
    for k in e.ledger.order:
        req=e.ledger.requests[k]
        if req['identity']['meta']['kind']=='smoke':
            actual=workers.submit(smoke_ok,e.ledger.receipts[k]['text']).result()
            require(actual==e.ledger.checks[k]['body']['item'],'L3 smoke '+k)
            smokes+=1
    def run(targets,expanded=False):
        waiting={}
        def collect(f):
            k,kinds=waiting.pop(f)
            r=f.result()
            row=jobmap[k][-1]
            for kind in kinds:
                v=r[kind];o=row[kind]
                same=v['ok']==o['ok'] and (not v['ok'] or canonical(o)==canonical(v))
                if not same:different.append(dict(key=k,kind=kind,old=sha(o),new=sha(v),flip=v['ok']!=o['ok']))
                results[k][kind]=v
                entries.append(dict(key=k,kind=kind,reason='expanded census' if expanded else reasons[(k,kind)],
                    ok=v['ok'],equal=same,classification=category(v),new_sha=sha(v),old_sha=sha(o),
                    exact_decl=v.get('exact_decl'),source_sha=v.get('source_sha'),
                    kernel=v.get('proofs',[]),lexical=v.get('lexical',[]),direct=v.get('semantic',[])))
        for k in sorted(targets):
            kinds=sorted(targets[k])
            if not kinds:continue
            if len(waiting)>=16:
                for f in cf.wait(waiting,return_when=cf.FIRST_COMPLETED).done:collect(f)
            f=workers.submit(clean_verdict,jobmap[k],kinds)
            waiting[f]=(k,kinds)
        for f in list(waiting):collect(f)
    run(selected)
    if different:
        rest={k:{c for c in ('full','lemma') if job[-1][c] is not None and c not in results[k]} for k,job in jobmap.items()}
        run(rest,True)
    entries.sort(key=lambda x:(x['key'],x['kind']))
    successes=Counter(z['kind'] for z in entries if z['ok'])
    coverage=Counter(z['kind'] for z in entries)
    report=dict(denominator=sum(population.values()),passed=sum(x['equal'] for x in entries),
        anomalies=len(different),unknown=0,population=dict(population),rechecked=dict(coverage),
        positive=dict(successes),negative=len(entries)-sum(successes.values()),smokes=smokes,
        not_sampled=sum(population.values())-len(entries),strata=strata,expanded=bool(different),
        differences=different,affected=sorted(set(a for x in different for a in affected(e.ledger,x['key']))),
        checks_sha=sha(entries),runtime='synthetic verifier' if e.s.synthetic else 'Lean 4.33.1 clean imports')
    return report,entries,results
