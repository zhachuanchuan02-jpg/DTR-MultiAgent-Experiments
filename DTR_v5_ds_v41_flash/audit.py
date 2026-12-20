from run import *
from verifier import AX
from main_stage import slots
def audit():
    plan=slots()
    assert len(plan)==150 and sum(x['repeat'] for x in plan)==18
    for x in plan:
        assert all(set(v)==set(ARMS) for v in x['queues'].values())
        assert all(len(v)==j and set(v)<=set(SEATS) for j,v in enumerate(x['masks']))
    qs={q['id']:q for q in loadqs('probe')}
    root=ROOT/'probe'
    records=[]
    configure(read(ROOT/'shield.json'))
    for p in sorted((root/'results').glob('*.json')):
        qid,b,a=p.stem.split('-');q=qs[qid]
        snapshot=None if b=='prefix' else read(root/'results'/f'{qid}-prefix-prefix.json')
        rounds=[]
        parent=None if not snapshot else snapshot['sha']
        for path in sorted((root/'rounds'/p.stem).glob('*.json')):
            x=check_sha(read(path),'round')
            assert x['parent']==parent and x['question']==qid
            parent=sha(x)
            assert [e['seat'] for e in x['events']]==list(SEATS)
            for e in x['events']:
                call=read(root/'calls'/(e['attempt']+'.json'))
                assert e['req_sha']==call['request_sha']==sha([call['messages'],params,api.MODEL])
                assert e['reply_sha']==sha(call['text']) and call['usage']==e['usage']
                assert e['new_peers']==([i for i in SEATS if i!=e['seat']] if a.startswith('on') and x['round']>=4 else [])
                assert e['old_cards']==([sha(c) for c in snapshot['body']['board']] if snapshot else [sha(c) for c in rounds[-1]['board']] if rounds else [])
                for v in [e['full'],e['lemma']]:
                    if v and v['ok']:
                        assert all(set(z['axioms'])<=AX for z in v['proofs'])
                        assert all(not re.search(r'\b(?:sorry|admit)\w*',t['body']) for t in v['items'])
                if e['verified']:assert e['full']['proofs'][-1]['type_hash']==q['type_hash']
            rounds.append(x)
        result=check_sha(read(p),'result')
        assert len(rounds)==(2 if b=='prefix' else 3) and result['history']==list(map(sha,rounds))
        events=[e for x in rounds for e in x['events']]
        assert result['solved']==any(e['verified'] for e in events)
        records.append(dict(id=qid,source=q['source'],domain=q['domain'],arm=a,solved=result['solved'],start=rounds[0]['prepared'],end=rounds[-1]['barrier'],length=sum(e['truncated'] for e in events),n=len(events),attempts=sum(e['attempted'] for e in events),**{k:sum(e['usage'][k] for e in events) for k in ['prompt_tokens','completion_tokens','total_tokens']}))
    assert len(records)==40 and len(list((root/'calls').glob('*.json')))==336
    write(root/'audit.jsonl',''.join(canonical(x)+'\n' for x in records))
    print('verified records',len(records))
if __name__=='__main__':audit()
