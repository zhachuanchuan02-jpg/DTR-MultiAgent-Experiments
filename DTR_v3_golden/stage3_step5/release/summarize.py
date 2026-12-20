"""Reconcile the sealed CSVs, estimate synchronous early stopping and check primary tests. Stdout only."""
import sys,os
def restricted(e,a):
    if e.startswith(('socket.','subprocess.','sqlite3.')):raise PermissionError(e)
    if e=='open' and (str(a[0]).split('/')[-1] in {'.env','auth.json','.zshrc'} or
                      a[2] & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC)):raise PermissionError('read only')
sys.addaudithook(restricted)
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction
from decimal import Decimal as D
from math import comb
import csv,hashlib,json
assert __debug__
root=Path(__file__).resolve().parents[1]
live=root/'live'
audit=live/'audit'
def read(p):return json.loads(p.read_bytes())
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rows(name):
    with (audit/name).open(newline='') as f:return list(csv.DictReader(f))
cert=read(root/'STAGE3_ACCEPTANCE.json')
cl=read(live/'INFERENCE_COMPLETE.json')
lock=read(root/'DISPATCH_STOPPED')
assert cert['status']=='STAGE3_ACCEPTANCE' and cert['live_data'] and not cl['synthetic']
assert all(digest(root/f)==v for f,v in lock['sha256'].items())
assert cert['artifacts']=={f.name:digest(f) for f in audit.iterdir()}
assert digest(live/'data/selection.json')==cl['selection'] and digest(live/'run.sqlite')==cl['ledger']
assert digest(root/'data/plan.json')==cl['plan']==cert['plan']
assert digest(root.parent/'STAGE3_PRIOR_PLAN.md')=='f84700b947fe9549167a5c88068da50cdf452bc77257116002f1564374432285'
assert digest(root/'data/prior.json')=='d7c36006046fa4a687097f93b7c7ea6a05bc5c8b504ce2f767f485071a8e00d8'
stats=read(audit/'statistics.json')
assert stats==cert['layers']['statistics'] and stats['differences']==0 and stats['path_a_sha256']==stats['path_b_sha256']
bill=cert['layers']['billing']
arms=rows('arms.csv')
calls=rows('calls.csv')
pairs=read(audit/'paired.json')
sel=read(live/'data/selection.json')
prior=read(root/'data/prior.json')['positions']
names=['Control','Keep','Random2','Whom','When','Reset4']
qs=[f'H{i:03}' for i in range(1,81)]
pre={x['p']:x for x in arms if x['arm']=='prefix'}
eligible=[p for p in qs if pre[p]['solved']=='0']
n=len(eligible)
assert list(pre)==qs and n==cert['eligible']==55 and len(arms)==410
assert eligible==sel['eligible']==[r['p'] for r in pairs] and set(eligible)==set(sel['assigned'])
bykey={(x['p'],x['arm']):x for x in arms}
assert len(bykey)==len(arms)
for i,(p,r) in enumerate(zip(eligible,pairs),1):
    a=sel['assigned'][p]
    assert a['position']==i and all(a[k]==prior[i-1][k] for k in ('position','order','draw'))
    assert [x['arm'] for x in arms if x['p']==p]==['prefix',*a['order']]
    for k in names:
        assert json.loads(bykey[p,k]['reset'])==a['actions'][k]
        assert int(bykey[p,k]['solved'])==r[k]
success=defaultdict(list)
attempts=Counter()
http=Counter()
for j,c in enumerate(calls,1):
    key=c['p'],c['arm']
    assert key in bykey and j==int(c['id'])
    attempts[key]+=1
    http[c['http']]+=1
    if c['status']=='ok':
        assert c['http']=='200' and int(c['prompt_tokens'])==int(c['uncached'])+int(c['cached'])
        assert int(c['reasoning_tokens'])<=int(c['completion_tokens'])
        assert int(c['prompt_tokens'])+int(c['completion_tokens'])==int(c['total_tokens'])
        success[key].append(c)
    else:
        assert c['status']=='failed' and c['http'] in ('503','0') and c['cash_cny']==c['total_tokens']==''
assert len(calls)==bill['attempts']==4610 and dict(http)==bill['http']
def totals(subset):
    out={k:sum(int(c[k]) for c in subset) for k in ('uncached','cached','completion_tokens','reasoning_tokens','total_tokens')}
    out.update(cny=sum((D(c['cash_cny']) for c in subset),D(0)),seats=len(subset),input=out['uncached']+out['cached'])
    return out
full=defaultdict(list)
early=defaultdict(list)
first=defaultdict(Counter)
for (p,k),x in bykey.items():
    group=success[p,k]
    rounds=(1,2) if k=='prefix' else (3,4,5)
    assert len(group)==int(x['successful_seats'])==4*len(rounds)
    assert {(int(c['r']),int(c['seat'])) for c in group}=={(r,s) for r in rounds for s in range(1,5)}
    assert attempts[p,k]==int(x['attempts'])
    f=int(x['first'])
    assert f in (0,*rounds) and bool(f)==bool(int(x['solved']))
    block=read(live/'data/blocks'/p/(k+'.json'))
    assert next((e['round'] for e in block['events'] if e['verified']),0)==f
    assert block['reset']==json.loads(x['reset'])
    t=totals(group)
    assert all(int(x[j])==t[j] for j in ('uncached','cached','completion_tokens','reasoning_tokens','total_tokens'))
    assert D(x['cost_cny'])==t['cny']
    full[k]+=group
    early[k]+=[c for c in group if not f or int(c['r'])<=f]
    first[k][f]+=1
def account(keys):
    a,b=(totals([c for k in keys for c in src[k]]) for src in (full,early))
    return dict(full=a,early=b,saved_cny=a['cny']-b['cny'],saved_pct=100*(1-b['cny']/a['cny']))
cost={k:account([k]) for k in ['prefix',*names]}
combined=account(['prefix',*names])
suffix=account(names)
t=combined['full']
assert t['seats']==cl['valid']==4600 and t['cny']==D(bill['cash_cny'])==D(cl['high'])
assert bill['usage']==dict(input_tokens=t['uncached'],cache_read_tokens=t['cached'],output_tokens=t['completion_tokens'],
                           reasoning_tokens=t['reasoning_tokens'],total_tokens=t['total_tokens'])
assert D(bill['last_balance_cny'])==D(cl['balance'])==D(read(live/'baseline.json')['summary_total'])-D(bill['peak_used'])
def contrast(g,x,y):
    up=sum(r[x]>r[y] for r in g)
    down=sum(r[x]<r[y] for r in g)
    return dict(up=up,down=down,tied=len(g)-up-down,net=up-down)
def test(name):
    z=contrast(pairs,name,'Random2')
    u,d,t=z['up'],z['down'],z['tied']
    exact=Fraction(sum(comb(u+d,i) for i in range(u,u+d+1)),2**(u+d))
    # Count the distribution of net wins in n independent draws of whole paired questions.
    mass=Counter()
    for a in range(n+1):
        for b in range(n-a+1):
            mass[a-b]+=comb(n,a)*comb(n-a,b)*u**a*d**b*t**(n-a-b)
    assert sum(mass.values())==n**n
    def percentile(v):
        sofar=0
        for m in sorted(mass):
            sofar+=mass[m]
            if 40*sofar>=v*n**n:return m
    ci=[percentile(1),percentile(39)]
    a=stats['contrasts'][name]
    assert all(a[k]==z[k] for k in ('up','down','tied')) and a['delta']==(u-d)/n
    assert exact==Fraction(a['p_fraction']) and float(exact)==a['p'] and [i/n for i in ci]==a['ci95']
    return exact
primary={k:test(k) for k in ['Control','Whom','When']}
adjusted=Fraction()
for j,(k,raw) in enumerate(sorted(primary.items(),key=lambda e:e[1])):
    adjusted=max(adjusted,min(1,(3-j)*raw))
    assert adjusted==Fraction(stats['contrasts'][k]['holm_fraction']) and float(adjusted)==stats['contrasts'][k]['holm']
    assert stats['contrasts'][k]['reject']==(adjusted<=Fraction(1,20))
def act(r,k):return sel['assigned'][r['p']]['actions'][k]
detail={}
for k in names:
    wins=sum(r[k] for r in pairs)
    assert wins==stats['wins'][k] and stats['all_questions'][k]==dict(solved=80-n+wins,n=80)
    groups=[[r for r in pairs if bool(act(r,k))==tr] for tr in (False,True)]
    masks=[sum(len(act(r,k))==a for r in pairs) for a in range(5)]
    detail[k]=dict(wins=wins,e2e=80-n+wins,masks=masks,triggers=n-masks[0],vs_reset4=contrast(pairs,k,'Reset4'),
        vs_keep=contrast(pairs,k,'Keep'),same_action_keep=contrast(groups[0],k,'Keep'),
        no_trigger_vs_random=contrast(groups[0],k,'Random2'),trigger_vs_random=contrast(groups[1],k,'Random2'),
        trigger_vs_keep=contrast(groups[1],k,'Keep'))
assert sum(i*m for k in names for i,m in enumerate(detail[k]['masks']))==cert['layers']['inputs']['resets_checked']
# Confirm both historical incidents using the already archived, local evidence.
recovery=read(live/'reconciliation/22/confirmed.json')
assert recovery['seats']==[158] and calls[157]['http']=='0'
a,b=recovery['readings']
keys=['success_calls','total_tokens','input_tokens','cache_read_tokens','output_tokens','reasoning_tokens']
baseline=read(live/'baseline.json')
assert all(a[k]==b[k] for k in keys)
initial=totals([c for c in calls[:161] if c['status']=='ok'])
assert [a[k]-baseline[k] for k in keys]==[initial[k] for k in ('seats','total_tokens','uncached','cached','completion_tokens','reasoning_tokens')]
assert calls[165]['status']=='ok' and calls[165]['request_sha']==calls[157]['request_sha']
e=read(live/'data/rounds/H030/Reset4/5.json')['body']['events']
assert [i['verified'] for i in e]==[True,False,True,True]
for j,x in enumerate(e):
    assert x['req_sha']==calls[2095+j]['request_sha']
    if x['verified']:assert x['full']['proofs'][-1]['base_type_hash']=='2198606076'
win_hist=Counter(sum(r[k] for k in names) for r in pairs)
output=dict(denominator=n,success_histogram={i:win_hist[i] for i in range(7)},first_round=first,detail=detail,primary=stats['contrasts'],cost=cost,all=combined,
            suffix=suffix,standalone={k:account(['prefix',k]) for k in names},
            accounting='CNY allocated from actual high water. First-pass replay retains all four seats of winning round.',
            incident_158=dict(retry_id=166,reads=2,unassigned_successes=0,unassigned_tokens=0),offline_only=True)
print(json.dumps(output,ensure_ascii=False,indent=2,default=str))
