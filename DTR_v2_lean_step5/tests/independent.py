"""Second implementation. Standard library only, no imports from the experiment.
All actions are checked against the recorded transfers and the independent
command-line proof ledger. This script does not contact the provider."""
from pathlib import Path
import json,hashlib,collections,csv,itertools,math,os,re,textwrap
from decimal import Decimal
R=Path(__file__).resolve().parents[1]
def j(p):return json.loads((R/p).read_text())
def lines(p):return [json.loads(x) for x in (R/p).read_text().splitlines()]
def sha(x):
    if type(x)!=str:x=json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'))
    return hashlib.sha256(x.encode()).hexdigest()
def action(s):
    # Separate field reader, without calling the online team module.
    s=re.sub(r'(?im)^[ \t]*`{3}(?:lean4?|text)?[ \t]*$','',s).strip()
    headers=list(re.finditer(r'(?im)^[ \t]*(?:\*\*)?(TIP|NOTE|FACT|JUSTIFY|PROOF)[ \t]*(?:[:：](?:\*\*)?[ \t]*|(?:\*\*)?[ \t]*(?:\r?\n|$))',s))
    fields={}
    for k,m in enumerate(headers):
        end=headers[k+1].start() if k+1<len(headers) else len(s)
        v=textwrap.dedent(s[m.end():end]).strip()
        name=m[1].lower()
        if name in ('proof','justify') and v.startswith(('by\n','by ')):v=v[3:].strip()
        fields[name]='' if v.upper() in ('NONE','N/A','-') else ' '.join(v.split())
    return sha([fields.get(k,'') for k in ('fact','justify','proof')])
def check():
    if not __debug__:raise RuntimeError('assertions disabled')
    audit=j('analysis/Gate1Audit.json')
    assert audit['ok'] and not audit['illegal_axioms'] and not audit['sorry']
    passed={x['event']:x for x in audit['items'] if x['match']}
    assert len(passed)==audit['verified']==audit['expected']
    calib=j('data/calibration.json')
    if (R/'data/pressure_active.json').exists():calib+=j('data/pressure_rule.json')['anchors']
    other=j('data/held_out.json')
    assert len(other)==86 and 10<=len(calib)<=16
    for k in ('id','alpha_sha','skeleton_sha','decl_sha','family','type_hash'):
        assert len({q[k] for q in calib+other})==len(calib)+len(other)
    targets={q['id']:q for q in calib}
    inspected=j('data/inspection.json')
    assert 2<=len(inspected)<=4 and set(inspected)<=set(targets)
    allarms={'on0','on2','on4','off0','off2','off4','placebo'}
    computed={};incoming=collections.Counter();clean=set();paid=set()
    def verified(q,arm,t,i,kind):return f'{q}_{arm}_{t}_{i}_{kind}' in passed
    for p in sorted((R/'logs/runs').glob('*/*.json')):
        run=json.loads(p.read_text());key,arm=run['id'],run['arm'];q=targets[key]
        assert key==p.parent.name and arm==p.stem
        assert arm=='prefix' or (key in inspected and arm in allarms)
        tag=sha("theorem DtrGoal "+q['binders']+" : "+q['goal']+" := by")
        assert run['decl_sha']==q['decl_sha']==tag
        snap=j('data/snapshots/'+key+'.json')
        assert sha(snap['body'])==snap['sha']==run['origin'] and snap['body']['q']==q
        if arm=='prefix':assert sha(run['events'])==snap['body']['events_sha']
        assert len(run['events'])==12
        y=[0]*4;vec=[];facts=0;private=0;bad=0;trunc=0
        for k,e in enumerate(run['events']):
            t,i=divmod(k,4);i+=1;t+=1
            c=f"logs/calls/{key}/{arm}/{t}.{i}.json"
            assert c not in paid
            paid.add(c);x=j(c);u=x['usage'];t+=0 if arm=='prefix' else 3
            assert e['seat']==i and e['round']==t and x['valid'] and x['model']=='step-5'
            a=x['request'];assert a['model']=='step-5' and a['max_tokens']==2048 and a['reasoning_effort']=='low'
            assert a['temperature']==.2 and a['seed']==int(sha(['DTR-G1-common-v1',tag,t,i])[:7],16)
            assert sha(a)==e['req_sha']==x['request_sha'] and sha(x['content'])==e['reply_sha']
            assert action(x['content'])==e['action']
            assert e['card_n']<=448
            if arm.startswith('off'):assert 'New messages from other seats\nempty' in a['messages'][1]['content']
            incoming['input_tokens']+=u['prompt_tokens']-u.get('cached_tokens',0)
            incoming['cache_read_tokens']+=u.get('cached_tokens',0)
            incoming['output_tokens']+=u['completion_tokens'];incoming['total_tokens']+=u['total_tokens']
            incoming['reasoning_tokens']+=u.get('reasoning_tokens',0)
            for kind in ('full','lemma'):
                ok=verified(key,arm,t,i,kind)
                assert ok==bool((e[kind] or {}).get('ok'))
                if ok:
                    k2=f'{key}_{arm}_{t}_{i}_{kind}'
                    clean.add(k2)
                    assert passed[k2]['goal_sha']==tag and passed[k2]['source_sha']==e[kind]['source_sha']
            won=int(verified(key,arm,t,i,'full'));y[i-1]|=won
            assert won==e['verified']
            good=int(verified(key,arm,t,i,'lemma'))
            facts+=good;private+=good*(1-int(e['shared']))
            bad+=not e['attempted'];trunc+=x['finish']=='length'
            vec.append([sha(a),e['action'],won])
        assert run['solved']==bool(sum(y))
        computed[key,arm]=dict(z=y,Y=max(y),v=vec,reset=run['reset'],facts=facts,private=private,bad=bad,truncated=trunc)
    normal_count=len(paid)
    assert normal_count==(len(calib)+7*len(inspected))*12
    # Isolated one-round settings. No new arm or snapshot in main table.
    plan=j('data/cap_plan.json')
    assert sha(plan)==(R/'data/cap_plan.sha256').read_text().strip()
    assert set(map(tuple,plan['order']))==set(itertools.product(inspected,('cap_low','cap_medium')))
    for key,arm in plan['order']:
        cap=j(f'logs/cap_judgments/{key}/{arm}.json')
        assert cap['one_round'] and cap['arm']==arm and cap['id']==key and len(cap['events'])==4
        assert cap['origin']==j('data/snapshots/'+key+'.json')['sha']
        for i,e in enumerate(cap['events'],1):
            c=f'logs/calls/{key}/{arm}/1.{i}.json'
            assert c not in paid
            paid.add(c);x=j(c);u=x['usage']
            assert x['valid'] and x['model']=='step-5' and e['round']==4 and e['seat']==i
            assert sha(x['content'])==e['reply_sha'] and e['action']==action(x['content'])
            assert sha(x['request'])==x['request_sha']==e['req_sha']==plan['trials'][key][arm][i-1]
            for main in ['on0','off0','placebo']:
                ctrl=j(f'logs/calls/{key}/{main}/1.{i}.json')['request']
                assert x['request']==dict(ctrl,max_tokens=4096,reasoning_effort=arm.split('_')[1])
            for field,k in [('cache_read_tokens','cached_tokens'),('output_tokens','completion_tokens'),('total_tokens','total_tokens'),('reasoning_tokens','reasoning_tokens')]:
                incoming[field]+=u.get(k,0)
            incoming['input_tokens']+=u['prompt_tokens']-u.get('cached_tokens',0)
            for kind in ('full','lemma'):
                ok=verified(key,arm,4,i,kind)
                assert ok==bool((e[kind] or {}).get('ok'))
                if ok:
                    t=f'{key}_{arm}_4_{i}_{kind}';clean.add(t)
                    assert passed[t]['goal_sha']==targets[key]['decl_sha'] and passed[t]['source_sha']==e[kind]['source_sha']
    assert set(passed)==clean
    assert len(paid)==len(list((R/'logs/calls').glob('*/*/*.json')))==normal_count+24
    assert set(q for (q,a) in computed if a=='prefix')==set(targets)
    stats=j('analysis/metrics.json');assert len(stats)==len(computed)
    for r in stats:
        v=computed[r['id'],r['arm']]
        assert (r['solved'],r['facts'],r['private'],r['attempts'],r['truncated'])==(v['Y'],v['facts'],v['private'],12-v['bad'],v['truncated'])
    checks={r['id']:r for r in j('analysis/invariants.json')}
    assert set(checks)==set(inspected)
    outcome={}
    for q in inspected:
        assert computed[q,'prefix']['Y']==0
        vs={a:computed[q,a]['v'] for a in allarms}
        mask=computed[q,'on2']['reset'];assert mask==computed[q,'off2']['reset'] and len(set(mask))==2
        assert computed[q,'placebo']['reset']==computed[q,'on0']['reset']==[]
        assert computed[q,'off4']['reset']==computed[q,'on4']['reset']==[1,2,3,4]
        outcome[q]={a:computed[q,a]['Y'] for a in allarms}
        for a in allarms:assert checks[q]['seat_success'][a]==computed[q,a]['z']
        stitched=[vs['off4' if (j%4+1) in mask else 'off0'][j] for j in range(12)]
        pairs={'placebo':(vs['on0'],vs['placebo']),'off_splice':(stitched,vs['off2'])}
        for k in '024':pairs['same_exposure_'+k]=(vs['on'+k],vs['off'+k])
        for g in ('on','off'):
            pairs[g+'_reset_two']=(vs[g+'0'],vs[g+'2'])
            pairs[g+'_reset_all']=(vs[g+'0'],vs[g+'4'])
        for name,(a,b) in pairs.items():
            obs=checks[q]['comparisons'][name]
            for col,metric in [(0,'input'),(1,'act'),(2,'same_success')]:
                assert obs[metric]==sum(x[col]==y[col] for x,y in zip(a,b))
                if col<2:assert obs[metric+'4']==sum(a[k][col]==b[k][col] for k in range(4))
            assert obs['ya']==max(x[2] for x in a) and obs['yb']==max(y[2] for y in b)
            assert obs['traj']==sum(all(a[k][1]==b[k][1] for k in range(i,12,4)) for i in range(4))
    bills=lines('logs/billing.jsonl');start=next(x for x in bills if x['label']=='Gate1_guard_baseline')
    assert Decimal(start['used'])==Decimal(bills[0]['used'])
    final=bills[-1];assert final['success_calls']-start['success_calls']==len(paid)
    for k in incoming:assert incoming[k]==final[k]-start[k],(k,incoming[k],final[k]-start[k])
    peak=max(Decimal(x['used']) for x in bills)-Decimal(start['used'])
    assert peak<Decimal(35)
    ac=j('analysis/account.json')
    assert abs(float(peak)-ac['highwater_delta'])<1e-8 and ac['total_with_tail']<35
    with (R/'analysis/cost_by_arm.csv').open() as f:byarm=list(csv.DictReader(f))
    assert len(byarm)==len(computed)+6 and all(int(r['n'])==(4 if r['arm'].startswith('cap_') else 12) for r in byarm)
    assert abs(sum(float(r['amount_cny']) for r in byarm)-ac['total_with_tail'])<.0001
    with (R/'analysis/calls.csv').open() as f:recs=list(csv.DictReader(f))
    assert len(recs)==len(paid)
    assert abs(sum(float(r['cny']) for r in recs)-ac['total_with_tail'])<.0001
    info=dict(prefix_n=len(calib),solved=sum(computed[q,'prefix']['Y'] for q in targets),keys=len(clean),calls=len(paid),
              posted=str(peak),arm_results=outcome,tokens=dict(incoming),all_checks=True)
    (R/'analysis/second_counts.json').write_text(json.dumps(info,indent=2)+'\n')
    print(info)
if __name__=='__main__':check()
