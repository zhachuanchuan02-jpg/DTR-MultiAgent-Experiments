"""Diagnostic only. Compare realized off2 with masked off0/off4 seats.
Never use the comparison to fill an outcome. Each row needs all three real arms."""
from common import *
from collections import Counter
import sys,csv
def main(final):
    plan=read(ROOT/'data/gate15_plan.json');ids=read(ROOT/'data/inspection.json')
    trials=[];seat_rows=[]
    for q in ids:
        directory=ROOT/'logs/runs'/q
        if not all((directory/('off'+k+'.json')).exists() for k in '024'):
            assert not final
            continue
        run={k:read(directory/('off'+k+'.json')) for k in '024'}
        assert len({x['origin'] for x in run.values()})==1 and sum(len(x['events']) for x in run.values())==36
        mask=plan['reset_map'][q]
        actual=[];reference=[]
        for i in range(1,5):
            res='4' if i in mask else '0'
            choose=lambda k:[s for s in run[k]['events'] if s['seat']==i]
            x=choose('2');y=choose(res)
            assert x[0]['req_sha']==y[0]['req_sha']
            values={}
            for k,a,b in zip(range(4,7),x,y):
                assert a['round']==b['round']==k and a['seat']==b['seat']==i
                assert a['peer_cards']==b['peer_cards']==0
                for e,t in [(a,'2'),(b,res)]:
                    rec=read(ROOT/'logs/calls'/q/('off'+t)/f'{k-3}.{i}.json')
                    assert e['req_sha']==sha(rec['request']) and e['reply_sha']==sha(rec['content'])
                for label,field in [('request','req_sha'),('action','action'),('reply','reply_sha')]:
                    values[label+str(k)]=int(a[field]==b[field])
            act=int(any(v['verified'] for v in x));ref=int(any(v['verified'] for v in y))
            actual.append(act);reference.append(ref)
            seat_rows.append(dict(q=q,seat=i,compared='off'+res,**values,
                     identical_all_actions=int(all(values['action'+str(t)] for t in range(4,7))),real=act,masked=ref,same_success=int(act==ref)))
        assert bool(max(actual))==run['2']['solved']
        trials.append(dict(q=q,actual=actual,ref=reference,observed=max(actual),ref_Y=max(reference),different=max(actual)!=max(reference)))
    n=len(seat_rows)
    res=dict(complete=final,cases=trials,teams=len(trials),mismatch_teams=sum(t['different'] for t in trials),
          seats=n,mismatch_seats=sum(1-x['same_success'] for x in seat_rows),request4=sum(x['request4'] for x in seat_rows),
          same_text4=sum(x['reply4'] for x in seat_rows),same_action4=sum(x['action4'] for x in seat_rows),
          same_trajectory=sum(x['identical_all_actions'] for x in seat_rows))
    if final:
        assert read(ROOT.parent/'GATE1_5_CLOSED')['closed'] and len(trials)==4
        with (ROOT/'analysis/paired_outcomes.csv').open() as f:
            d={r['q']:r for r in csv.DictReader(f) if r['g']=='off'}
        for r in trials:
            assert r['ref_Y']==int(d[r['q']]['combination_ref']) and r['observed']==int(d[r['q']]['Y2'])
        put(ROOT/'analysis/no_splice.json',res)
        with (ROOT/'analysis/no_splice.csv').open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=list(seat_rows[0]));w.writeheader();w.writerows(seat_rows)
    print({k:v for k,v in res.items() if k!='cases'})
if __name__=='__main__':main('--interim' not in sys.argv)
