"""Read-only rejoin of each wave, billed attempt and sanitized receipt.
Can be run on completed waves while the pilot is still submitting.
"""
import json,hashlib,collections,sys,math
from decimal import Decimal as D
from pathlib import Path
base=Path(__file__).resolve().parents[1];logs=base/'logs'
def read(p):return json.loads(p.read_bytes())
def stream(f):return [json.loads(x) for x in (logs/f).read_text().splitlines()]
def check(final):
    if not __debug__:raise RuntimeError('assertions required')
    bs=stream('batches.jsonl');desk=stream('billing.jsonl')
    ledger={x['label']:x for x in desk if x['label'].endswith('.pre') or x['label'].endswith('.post')}
    allraw={p.stem for p in (logs/'transmissions').glob('*.json')}
    base=next(x for x in desk if x['label']=='Gate1_5_start')
    pre=D(desk[0]['used'])
    assert pre==D(base['used']) and all(D(x['delta'])==D(x['used'])-pre and x['currency']=='CNY' for x in desk)
    reserves={a['label']:a for a in stream('reservations.jsonl')}
    actual={p.name for p in (logs/'transmissions').glob('*.json')}
    known=set();tried=0;already=set();retry=collections.Counter();done=0;elapsed=[]
    failed=stream('failed.jsonl') if (logs/'failed.jsonl').exists() else []
    negs=sum(D(x['delta'])<D(y['delta']) for x,y in zip(desk[1:],desk))
    issues=collections.Counter()
    at=[]
    for x in bs:
        wave=x['batch'];prior=x['before'];post=x['after']
        t=read(logs/'transmissions'/(wave+'.json'))
        assert wave not in already and wave in allraw
        already.add(wave)
        assert t['before']==prior==ledger[wave+'.pre']
        assert wave+'.post' in ledger and post in desk
        assert post['label'] in {wave+'.post',wave+'.settle'} and prior['utc']<=t['utc']<=post['utc']
        assert prior['success_calls']==base['success_calls']+done
        assert x['success']==post['success_calls']-prior['success_calls']
        assert D(post['used'])-D(prior['used'])==D(x['paid'])
        assert len(x['seats'])==len(t['digests'])==len(t['seats']) and [s+1 for s in t['seats']]==x['seats']
        assert len(set(t['seats']))==len(t['seats']) and all(1<=s<=4 for s in x['seats'])
        g=reserves[wave+'.pre']
        assert D(g['high'])<D('18.5') and D(g['estimate'])<D('18.5')
        assert D(g['exposure'])+D(g['inflight'])<=D('20') and D(g['total_high'])+D(g['inflight'])<=D('35')
        assert not g['new'] or max(D(g['high']),D(g['estimate']))+D('.92')<D('18.5')
        good=0
        for s,h in zip(x['seats'],t['digests']):
            tried+=1
            label=x['q'],x['arm'],x['r'],s
            assert label not in known
            bad=[a for a in failed if a['batch']==wave and s==a['seat']]
            if bad:
                assert len(bad)==1 and not bad[0]['valid']
                issues[bad[0].get('http')]+=1
                retry[label,h]+=1
                continue
            f=logs/'calls'/x['q']/x['arm']/(str(x['r'])+'.'+str(s)+'.json')
            v=read(f);u=v['usage']
            assert v['valid'] and v['batch']==wave and v['seat']==s
            p=json.dumps(v['request'],ensure_ascii=False,separators=(',',':'),sort_keys=True)
            assert hashlib.sha256(p.encode()).hexdigest()==h==v['request_sha']
            assert v['utc_start']==t['utc'] and t['utc']<=v['utc_end']<=post['utc']
            assert u['total_tokens']==u['completion_tokens']+u['prompt_tokens']
            assert u['completion_tokens']<=v['request']['max_tokens'] and 0<=u.get('reasoning_tokens',0)<=u['completion_tokens']
            assert 0<=u.get('cached_tokens',0)<=u['prompt_tokens'] and v['latency_s']>0
            if any(a==label for a,b in retry):assert retry[label,h]>0
            known.add(label);good+=1
        done+=good
        assert good==x['success']
        at.append({'batch':wave,'tried':len(x['seats']),'accepted':good,'utc':post['utc'],'prefix':x['arm']=='prefix'})
    if final:
        assert allraw==already and len(bs)==len(ledger)//2
        assert tried==desk[-1]['total_calls']-base['total_calls']
        assert done==desk[-1]['success_calls']-base['success_calls']==len(list((logs/'calls').glob('*/*/*.json')))
        assert tried-done==len(failed)==sum(issues.values())==desk[-1]['failed_calls']-base['failed_calls']
        assert all(k in known for k,h in retry)
        assert (base['currency'],desk[-1]['currency'])==('CNY','CNY')
        assert max(D(x['delta']) for x in desk)<=D('20') and max(D(x['used']) for x in desk)-D('109.5799')<=D(35)
    summary=dict(completed_waves=len(bs),success=done,tries=tried,paired_meter_checks=len(bs),negative_meter_changes=negs,
                 failures=dict(issues),retried_same_request=sum(retry.values()),max_concurrency=max(len(b['seats']) for b in bs),
                 desk_count=len(desk),first=desk[0]['utc'],as_of=desk[-1]['utc'],final=final)
    if final:(logs.parent/'analysis/receipts_audit.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary)
if __name__=='__main__':check('--interim' not in sys.argv)
