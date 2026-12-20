from run import *
from main_stage import slots
configure(read(ROOT/'shield.json'))
qs=loadqs('candidate_pool')
for q in qs:
    request(q,'prefix','prefix',1,1,*start(q,'prefix','prefix',None,None),None,None)
q=loadqs('probe')[0]
x=read(Path('probe/results')/(q['id']+'-prefix-prefix.json'))
masks=slots()
for j,slot in enumerate(masks):
    for b in ('primary','repeat'):
        if b=='repeat' and not slot['repeat']:continue
        for a in slot['queues'][b]:
            priv,c0,board,origin,clear=start(q,b,a,slot,x)
            assert len(clear)==int(a[-1]) and sha(c0)==sha(x['body']['board'])
            for i in SEATS:
                assert priv[i-1]==(blank() if i in clear else x['body']['private'][i-1])
                if j==0:
                    for r in (3,4,5):
                        req=request(q,b,a,r,i,priv,c0,[] if r==3 else c0,origin,clear,None,slot)
                        assert len(req[1]['new_peers'])==(3 if a.startswith('on') and r>3 else 0)
print('offline masks and request construction ok',len(qs),len(masks))
