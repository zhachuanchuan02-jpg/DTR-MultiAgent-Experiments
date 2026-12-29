"""Independent rollup from receipts and plain-CLI audited item IDs, without the primary aggregators."""
import csv,hashlib,json,re,collections,statistics as st
from decimal import Decimal as D
from pathlib import Path
R=Path(__file__).resolve().parents[1]
def read(p):return json.loads((R/p).read_text())
def sha(x):
    b=x.encode() if isinstance(x,str) else json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()
    return hashlib.sha256(b).hexdigest()
def body(s):
    t='\n'.join(t for t in s.splitlines() if not re.match(r'^\s*```(?:lean4?|text)?\s*$',t,flags=re.I))
    parts=re.split(r'(?im)^\s*(?:\*\*)?(PROOF|FACT|NOTE|TIP|JUSTIFY)(?:\*\*)?\s*(?::|：)?[ \t]*(?:\r?\n|$)',t)
    cells={key.upper():v.strip() for key,v in zip(parts[1::2],parts[2::2])}
    proof=re.sub('^by[ \n]','',cells.get('PROOF','')).strip()
    return proof.upper() not in ('','NONE','-','N/A')
def check():
    if not __debug__:raise RuntimeError('assertions needed')
    plan=read('data/gate15_plan.json');qs=read('data/calibration.json')
    assert sha(plan)==(R/'data/gate15_plan.sha256').read_text().strip()
    audit=read('analysis/Gate15Audit.json')
    assert audit['ok'] and audit['verified']==audit['hash_matched']==len(audit['items'])
    auth={q['id']:sha('theorem DtrGoal '+q['binders']+' : '+q['goal']+' := by') for q in qs}
    verified={x['event'] for x in audit['items']}
    assert len(verified)==audit['expected']
    for x in audit['items']:
        assert x['match'] and x['goal_sha']==auth[x['event'].split('_')[0]]
        assert set(x['rechecked_axioms']) <= {'propext','Classical.choice','Quot.sound'}
    assert hashlib.sha256((R/'lean_env/Gate15Audit.lean').read_bytes()).hexdigest()==audit['source_sha']
    assert hashlib.sha256((R/'logs/Gate15Audit.log').read_bytes()).hexdigest()==audit['log_sha']
    allrows=collections.defaultdict(list);total=collections.Counter()
    for p in sorted((R/'logs/calls').glob('*/*/*.json')):
        x=read(p);q=p.parent.parent.name;a=p.parent.name
        assert q in auth and a in ('prefix','on0','on2','on4','off0','off2','off4')
        t,i=map(int,p.stem.split('.'));t+=3*(a!='prefix')
        u=x['usage'];req=x['request'];v=x['content']
        assert x['valid'] and x['model']==req['model']=='step-5'
        assert req['max_tokens']==4096 and req['temperature']==.2 and req['reasoning_effort']=='low'
        assert x['request_sha']==sha(req) and x['seat']==i
        assert (plan['third_rule'] in req['messages'][1]['content'])==(t==3)
        total.update(dict(input=u['prompt_tokens']-u.get('cached_tokens',0),cache=u.get('cached_tokens',0),output=u['completion_tokens'],reasoning=u.get('reasoning_tokens',0),tokens=u['total_tokens']))
        base=f'{q}_{a}_{t}_{i}'
        r=body(v)
        allrows[q,a].append(dict(seat=i,round=t,full=base+'_full' in verified,lemma=base+'_lemma' in verified,
                                 length=x['finish']=='length',body=r,noncut_body=r and x['finish']!='length',latency=x['latency_s']))
    wins={};out={};checked=0
    main={(v['id'],v['arm']):v for v in read('analysis/metrics.json')}
    assert set(main)==set(allrows)
    for (q,a),d in allrows.items():
        assert len(d)==len(set((x['seat'],x['round']) for x in d))==12
        count={k:sum(x[k] for x in d) for k in ['full','lemma','length','body','noncut_body']}
        m=main[q,a]
        assert (count['full'],count['lemma'],count['length'],count['body'])==(m['wins'],m['facts'],m['truncated'],m['attempts']),(q,a,count)
        checked+=count['full']+count['lemma']
        picked=[int(any(x['full'] for x in d if x['seat']==i)) for i in range(1,5)]
        wins[q,a]=max(picked)
        assert wins[q,a]==m['solved']
        out.setdefault(q,{})[a]=dict(**count,successful_seats=picked,solved=wins[q,a],mean_seconds=st.mean(x['latency'] for x in d))
    assert checked==len(verified)
    unsolved=[i for i in plan['order'] if not wins[i,'prefix']]
    assert unsolved[:4]==read('data/inspection.json')
    assert not any(a!='prefix' and i not in unsolved[:4] for i,a in wins)
    for d in read('analysis/invariants.json'):
        for a,v in d['seat_success'].items():assert out[d['id']][a]['successful_seats']==v
    count=12*len(allrows)
    l=read('analysis/account.json'); assert dict(total)==l['total_tokens'] and count==l['call_count']
    bills=[json.loads(v) for v in (R/'logs/billing.jsonl').read_text().splitlines()]
    assert count==bills[-1]['success_calls']-bills[0]['success_calls']
    assert max(D(x['used']) for x in bills)-D('109.5799')==D(str(l['project_highwater']))
    assert max(D(x['delta']) for x in bills)<=D(20)
    assert D(str(l['project_reserved']))<=D(35)
    stages={h:sum(wins[q,a] for q,a in wins if a==h) for h in ['prefix']+plan['arms']}
    res=dict(verified_claims=checked,responses=count,totals=total,solves=stages,unsolved=unsolved,outcomes=out,consistent=True)
    (R/'analysis/second_counts.json').write_text(json.dumps(res,indent=2)+'\n')
    print('independent statistics:',count,checked,stages,unsolved)
if __name__=='__main__':check()
