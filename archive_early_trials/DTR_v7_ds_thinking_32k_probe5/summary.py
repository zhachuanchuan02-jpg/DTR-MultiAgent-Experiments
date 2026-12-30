from probe import *
from statistics import mean
import math
def stats(base,limit):
    PARAM.update(max_tokens=limit)
    rows=[]; detail=[]; starts=[]; ends=[]
    for k,q in qs.items():
        f=base/k/'prefix'
        chain=[];prev=[];seat=[]
        for r in (1,2):
            a=read(f/f'r{r}.json')
            assert a['parent']==sha(prev or None)
            for i in SEATS:
                validate(f,q,'prefix',r,i,prev,None,[])
                p=f/f'r{r}s{i}.reply'
                x=read(p);e,pr,c=a['items'][i-1]
                assert x['request_sha']==e['req_sha'] and sha(x['content'])==e['reply_sha'] and e['finish']==x['finish']
                assert e['seat']==i and e['round']==r and x['attempt']==1
                assert sha(pr)==e['private_sha'] and sha(c)==e['card_sha']
                if base==out:
                    assert x['http']==200
                    if r==1:assert read(p.with_suffix('.input'))==read(old/k/'prefix'/p.with_suffix('.input').name)
                u=x['usage'];n=u['completion_tokens'];t=u['completion_tokens_details']['reasoning_tokens']
                assert 0<=t and n+u['prompt_tokens']==u['total_tokens']
                seat.append(dict(id=k,r=r,s=i,length=x['finish']=='length',empty=e['full_class']=='empty',action=e['has_action'],proof=e['attempted'],verified=e['verified'],reason=t,body=max(0,n-t) if x["content"] else 0,overflow=t>n,blank=not x["content"],total=n,seconds=x['seconds']))
                starts.append(p.stat().st_mtime-x['seconds'])
            prev=a['items'];chain.append(prev)
        s=read(f/'snapshot.json')
        assert history(f.parent,s)==prev and notes(chain)==s['notes'] and s['solved']==any(z['verified'] for z in seat)
        ends.append((f/'snapshot.json').stat().st_mtime)
        detail.append(dict(id=k,fact=len(s['notes']['lemma']),tip=len(s['notes']['idea']),solved=s['solved'],**{j:sum(z[j] for z in seat) for j in ('length','empty','action','proof','total')}))
        rows+=seat
    assert len(rows)==40
    vals=sorted(z['total'] for z in rows)
    wall=max(ends)-min(starts) if base==old else read(out/'end.json')-read(out/'start.json')
    return dict(rows=rows,detail=detail,wall=wall,p90=vals[35],peak=max(vals),**{j:sum(z[j] for z in rows) for j in ('length','empty','action','proof','total',"overflow","blank","reason","body",'seconds')},**{j:sum(z[j] for z in detail) for j in ('fact','tip','solved')},**{j+'q':sum(bool(z[j]) for z in detail) for j in ('fact','tip')})
if __name__=='__main__':
    a=stats(old,8192)
    put(ROOT/'baseline.json',a)
    print({k:v for k,v in a.items() if k not in ['rows','detail']})
