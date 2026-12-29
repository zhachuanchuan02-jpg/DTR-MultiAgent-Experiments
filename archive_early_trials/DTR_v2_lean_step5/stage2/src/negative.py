"""Deterministic negative-control sample. Only records that reached Lean are eligible."""
from design import *
from boundary_audit import replay
import verifier
from unittest.mock import patch
import team
def select(cases):
    sample={};sizes=Counter()
    for j,a in cases:
        v=read(LOG/'runs'/j/(a+'.json'))
        strata=j,('rep_' if repeat(a)else '')+('p' if a=='prefix'else branch(a)[:-1])
        for e in v['events']:
            for kind in ['lemma','full']:
                r=e[kind]
                if not r or r['ok']:continue
                err=r.get('error','')
                if not err or err in ('identical to target','no PROOF submitted') or err.startswith('safety:'):continue
                key=j,a,e['round'],e['seat'],kind
                score=sha(['DTR-S2-negative-audit-v1',key])
                sample[strata]=min(sample.get(strata,('z',None)),(score,key))
                sizes[strata]+=1
    return {x[1] for x in sample.values()},sum(sizes.values())
def check(cases):
    chosen,pop=select(cases);events=[];t0=utctime()
    cases=sorted(set((k[0],k[1])for k in chosen));qs=case_map()
    def judge(q,a,r,i,body,visible,side,online):
        key=q['id'],a,r,i,'lemma' if side else 'full'
        if key not in chosen:return
        record=w.verify(q,body,visible,side)
        assert not online['ok'] and not record.get('error','').startswith('safety:')
        events.append(dict(key=list(key),ok=not record['ok'],source=sha([body,side]),err_sha=sha(online['error']),check_sha=sha(record.get('error','')),seconds=record['seconds']))
    assert fhash(ROOT/'audit_env/WorkerExact.lean')==fhash(ROOT/'lean_env/WorkerExact.lean')
    with patch.object(verifier,'ENV',ROOT/'audit_env'),verifier.Worker()as w:
        for id,a in cases:
            q=qs[id]
            replay(q,read(team.event_path(q,a)),judge)
    assert chosen=={tuple(x['key'])for x in events}
    info=dict(utc_start=t0,utc_end=utctime(),ok=all(x['ok']for x in events),eligible=pop,sample=len(events),false_reject=sum(not v['ok']for v in events),
         rule='min SHA256 per question and prefix, on, off, repeat-on, repeat-off with Lean failures',items=events)
    print('negative sample',len(events),'discordances',info['false_reject'],flush=True)
    return info
