from pathlib import Path
from collections import defaultdict
from hashlib import sha256
import json
R=Path(__file__).resolve().parents[1]
def read(p):return json.loads((R/p).read_bytes())
def digest(p):return sha256((R/p).read_bytes()).hexdigest()
def check():
    lock=read('../GATE1_5_CLOSED')
    assert lock['closed'] and lock['authorized_next_stages']==[] and not lock['main']
    p=read('data/gate15_plan.json')
    assert len(p['order'])==8 and len(p['arms'])==6 and p['stage']=='Gate 1.5'
    assert read('data/authorization.json')['plan']==lock['plan_sha']
    for file,h in p['hashes'].items():assert digest(file)==h
    b=[json.loads(x) for x in (R/'logs/batches.jsonl').read_text().splitlines()]
    seq=[];seen=defaultdict(list)
    for row in b:
        x=(row['q'],row['arm'])
        if not seq or x!=seq[-1]:seq.append(x)
        seen[x].append(row['r'])
        assert row['after']['utc']<lock['closed_utc']
    pre=read('data/inspection.json')
    first=read('data/authorization.json')['open_utc']
    assert p['timestamp']<=first<b[0]['before']['utc']
    assert seq==[(j,'prefix') for j in p['order']]+[(j,a) for j in pre for a in p['order_by_id'][j]]
    assert len(seq)*12==lock['responses']
    assert all(v==sorted(v) and set(v)=={1,2,3} for v in seen.values())
    no_earlier=max(x['after']['utc'] for x in b if x['arm']=='prefix')
    no_later=min(x['before']['utc'] for x in b if x['arm']!='prefix')
    assert no_earlier < read('data/semantic_lock.json')['utc'] < no_later
    for i in pre:
        f=read('data/snapshots/'+i+'.json')
        assert not f['body']['solved']
        for arm in p['arms']:
            t=read('logs/runs/'+i+'/'+arm+'.json')
            assert t['origin']==f['sha']
            reset=[] if arm[-1]=='0' else p['reset_map'][i] if arm[-1]=='2' else [1,2,3,4]
            assert t['reset']==reset
            for e in t['events']:
                assert e['peer_cards']==(3 if arm.startswith('on') and e['round']>4 else 0)
                assert e['card_n']<=448
                for dep in e['visible_in']:
                    seat=int(dep[-1]);r=int(dep[-2])
                    if r<=3 and (dep not in e['public_in']):assert seat not in reset and seat==e['seat']
                    if r>3 and seat!=e['seat']:assert arm.startswith('on') and dep in e['public_in']
    print('Registered sequence matches',len(seq),'runs. Pre-locked review, barriers, assignments and budgets checked.')
if __name__=='__main__':check()
