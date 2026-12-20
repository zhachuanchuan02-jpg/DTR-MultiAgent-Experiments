"""Independent checks before frozen data leave the prefix stage."""
from common import *
from pilot import selected,draft_path
def check(final=False):
    qs,p=selected();n=0;l=0;f=0;tr=0;partial=False;wins=[]
    for q in qs:
        i=q['id']
        if not draft_path(q).exists():
            if final:raise RuntimeError('missing prefix')
            partial=True;continue
        assert not partial
        d=read(draft_path(q));n+=1
        assert d['q']==q and d['config']==p['options']
        assert len(d['events'])==12 and len(d['barriers'])==3
        assert d['barriers'][-1]['board_sha']==sha(d['board']) and d['barriers'][-1]['private_sha']==sha(d['priv'])
        for j,e in enumerate(d['events']):
            a=read(ROOT/'logs/calls'/i/'prefix'/f"{j//4+1}.{j%4+1}.json")
            assert e['req_sha']==a['request_sha']==sha(a['request']) and a['valid'] and a['model']=='step-5'
            assert sha(a['content'])==e['reply_sha']
            assert e['round']==j//4+1 and e['seat']==j%4+1 and e['peer_cards']==0
            assert (p['third_rule'] in a['request']['messages'][1]['content'])==(j>=8)
            assert e['shared']==(e['round']==2 and bool((e['lemma'] or {}).get('ok')) and set(e['lemma']['direct'])<=set(e['public_in']))
            tr+=e['finish']=='length'
            for kind in ['lemma','full']:
                z=e[kind]
                if z and z['ok']:
                    assert z['decl_sha']==q['decl_sha']
                    assert set(z['proofs'][-1]['axioms'])<={'propext','Classical.choice','Quot.sound'}
                    if kind=='full':f+=1
                    else:l+=1
        if any(e['verified'] for e in d['events']):wins.append(i)
    result=dict(n=n,responses=12*n,solved=wins,full=f,lemma=l,length=tr,requests_ok=True)
    if final:put(ROOT/'analysis/draft_check.json',result,locked=True)
    print(result)
if __name__=='__main__':
    import sys
    check('--final' in sys.argv)
