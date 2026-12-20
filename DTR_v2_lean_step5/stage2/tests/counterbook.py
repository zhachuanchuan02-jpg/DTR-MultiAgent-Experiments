"""Independent reconciliation. No project, dispatch or ledger imports. Start from token receipts."""
import sys,json,collections,hashlib
from pathlib import Path
from decimal import Decimal as N
R=Path(__file__).resolve().parents[1]
L=R/'logs'
def load(p):return json.loads(p.read_bytes())
def journal(k):
    f=L/(k+'.jsonl')
    return [json.loads(s)for s in f.read_text().splitlines()] if f.exists() else []
def tally():
    assert __debug__
    b=journal('billing');start=b[0];z=b[-1];transfers=journal('batches')
    results=collections.defaultdict(list);bad=journal('failures');failures=collections.Counter(d['batch']for d in bad)
    answers=sorted((L/'calls').glob('*/*/*.json'))
    for p in answers:
        r=load(p);u=r['usage'];x=r['request'];h=hashlib.sha256(json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        assert r['valid']and h==r['request_sha']and r['model']==x['model']=='step-5'
        assert x['max_tokens']==4096 and x['reasoning_effort']=='low'and x['temperature']==.2
        assert int(p.stem.split('.')[1])==r['seat']and u['prompt_tokens']+u['completion_tokens']==u['total_tokens']
        assert r['batch'].startswith(p.parent.parent.name+'.'+p.parent.name+'.r'+p.stem[0]+'.')
        results[r['batch']].append(r)
    counters=['total_calls','failed_calls','success_calls','total_tokens','reasoning_tokens','cache_read_tokens','input_tokens','output_tokens']
    def nums(row):return collections.Counter({k:row[k]for k in counters})
    c=nums(z);head=nums(start)
    assert head['total_calls']==2173 and head['success_calls']==2138 and head['failed_calls']==35
    bill_by_time={x['utc']:x for x in b}
    # Reconstruct exposure without the production state/price functions.
    high={};cash0=N(start['used']);old=N('109.5799');peak=cash0;diffs=[];risk=[]
    for v in b:
        m=N(v['used'])
        if m>peak:
            diffs.append([v['utc'],format(m-peak,'.4f'),v['success_calls']-2138]);peak=m
        high[v['utc']]=peak
    assert cash0==N('131.2467')and diffs[0][2]==1
    carry=N(diffs[0][1]);assert abs(carry-N('.023565'))<N('.001')
    for k in reversed(transfers):
        name=k['batch'];tx=load(L/'transmissions'/(name+'.json'));pre=k['before'];post=k['after']
        assert bill_by_time[pre['utc']]==pre and bill_by_time[post['utc']]==post
        assert nums(post)==c
        res=results.pop(name,[]);n=len(res);nf=failures.pop(name,0)
        assert n+nf==len(tx['seats']) and n==k['success']
        reported=post['total_calls']-pre['total_calls']-n
        assert 0<=reported<=nf
        if nf>reported:
            fallen=[x for x in bad if x['batch']==name and x['http']==0]
            assert len(fallen)>=nf-reported
            timestamps=[x['utc']for x in b if x['label'].startswith(name+'.post')]
            assert len(timestamps)>=7
            assert (__import__('datetime').datetime.fromisoformat(timestamps[-1])-__import__('datetime').datetime.fromisoformat(timestamps[0])).total_seconds()>=115
        c.subtract(total_calls=n+reported,failed_calls=reported,success_calls=n)
        for row in res:
            y=row['usage'];hits=y.get('cached_tokens',0)
            c.subtract(total_tokens=y['total_tokens'],input_tokens=y['prompt_tokens']-hits,cache_read_tokens=hits,output_tokens=y['completion_tokens'],reasoning_tokens=y.get('reasoning_tokens',0))
        assert nums(pre)==c
        un=c-head;paid=high[pre['utc']]-old
        p=(N('18.896265')*un['output_tokens']+N('.724626')*un['cache_read_tokens']+N('7.026377')*un['input_tokens'])/N(10**6)
        waiting=max(N(0),p+cash0+N('.023565')-high[pre['utc']])
        liability=max(N('22.22')+p,paid+N('.08')+waiting*N('1.3'))
        risk.append(liability+N(tx['inflight']))
    assert c==head and not results and not failures
    assert max(risk)<270
    assert len(answers)==z['success_calls']-2138 and len(bad)>=z['failed_calls']-35
    assert sum(N(t[1])for t in diffs)==max(high.values())-cash0
    return dict(ok=True,valid=len(answers),failed=z['failed_calls']-35,client_only=len(bad)-z['failed_calls']+35,batches=len(transfers),reads=len(b),statuses=dict(collections.Counter(str(e['http'])for e in bad)),tokens={k:z[k]-start[k]for k in counters if k.endswith('tokens')},opening=str(cash0),carry=diffs[0][1],peak=format(peak,'.4f'),cash=format(peak-cash0-carry,'.4f'),project=format(peak-old,'.4f'),max_at_risk=format(max(risk),'.4f'),windows=diffs[1:])
if __name__=='__main__':
    print(json.dumps(tally(),separators=(',',':'),sort_keys=True))
