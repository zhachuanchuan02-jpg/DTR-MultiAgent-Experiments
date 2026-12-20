"""Observed seat exposures. Descriptive only; repeated wins by a seat are counted once per arm."""
from common import *
import csv
from collections import Counter
def main():
    assert read(ROOT.parent/'GATE1_5_CLOSED')['closed']
    ind=read(ROOT/'analysis/second_counts.json')
    checked=read(ROOT/'analysis/Gate15Audit.json')
    assert ind['consistent'] and checked['ok']
    arms=read(ROOT/'data/gate15_plan.json')['arms']
    valid={x['event'] for x in checked['items']}
    cases=ind['unsolved'];output=[];byseat=[]
    for q in cases:
        for arm in arms:
            trial=read(ROOT/'logs/runs'/q/(arm+'.json'))
            events=trial['events']
            wins=[e for e in events if f"{q}_{arm}_{e['round']}_{e['seat']}_full" in valid]
            seats=sorted(set(e['seat'] for e in wins))
            first=min((e['round'] for e in wins),default=None)
            first_winners=sorted({e['seat'] for e in wins if e['round']==first})
            first_link=any(e['peer_cards']>0 for e in wins if e['round']==first)
            prior={e['seat']:e for e in read(ROOT/'logs/runs'/q/'prefix.json')['events'] if e['round']==3}
            assert [int(i in seats) for i in range(1,5)]==ind['outcomes'][q][arm]['successful_seats']
            output.append(dict(q=q,arm=arm,reset=''.join(map(str,trial['reset'])),solved=int(bool(seats)),
                 first=first,winners=''.join(map(str,seats)),first_winners=''.join(map(str,first_winners)),active_board_at_first=int(first_link),
                 first_all_kept=int(bool(first_winners) and not set(first_winners)&set(trial['reset'])),
                 first_all_reset=int(bool(first_winners) and set(first_winners)<=set(trial['reset']))))
            for i in range(1,5):
                byseat.append(dict(q=q,arm=arm,seat=i,reset=int(i in trial['reset']),won=int(i in seats),
                   first_winner=int(i in first_winners),prev_submitted=int(prior[i]['attempted'])))
    stats={}
    for i in range(1,5):
        k=[x for x in byseat if x['seat']==i]
        held={x['q'] for x in k if x['arm']=='on2' and not x['reset']}
        assert held=={x['q'] for x in k if x['arm']=='off2' and not x['reset']}
        by={}
        for name,n in (('kept',0),('reset',1)):
            s=[x for x in k if x['reset']==n]
            by[name]=dict(n=len(s),wins=sum(x['won'] for x in s),first=sum(x['first_winner'] for x in s))
        stats[i]=dict(kept_in_half=len(held),**by)
    def tot(a):
        sel=[x for x in output if x['arm'].startswith(a)]
        return dict(arms=len(sel),recovered=sum(x['solved'] for x in sel),round4=sum(x['first']==4 for x in sel),
             first_after_peer_input=sum(x['active_board_at_first'] for x in sel),first_all_kept=sum(x['first_all_kept'] for x in sel),
             first_all_reset=sum(x['first_all_reset'] for x in sel),seat2_at_first=sum('2' in x['first_winners'] for x in sel))
    summary=dict(by_seat=stats,by_mode={k:tot(k) for k in ['on','off']},all=tot(''))
    assert summary['all']['recovered']==read(ROOT/'analysis/summary.json')['suffix']['solved']
    put(ROOT/'analysis/seat_diagnostics.json',summary)
    for name,rows in [('first_solution',output),('seat_exposure',byseat)]:
        with (ROOT/'analysis'/(name+'.csv')).open('w',newline='') as f:
            wr=csv.DictWriter(f,fieldnames=list(rows[0]));wr.writeheader();wr.writerows(rows)
    print('first solution and exposure',summary['all'])
if __name__=='__main__':main()
