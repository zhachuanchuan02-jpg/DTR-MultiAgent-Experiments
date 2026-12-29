"""Pure offline warm-up. Never changes any experimental ID, draft or outcome."""
from review import *
from rawcodec import unpack,decode
import events,from_receipts,clean,boundary_audit,contextlib,io
from unittest.mock import patch
def test():
    n=0;nclaims=0
    for j,b in drafts():
        q=b['q'];r=dict(b,id=j,arm='prefix',reset=[],solved=any(e['verified']for e in b['events']),decl_sha=q['decl_sha'])
        k=list(unpack(q,'prefix',r))
        for featured,it,out in k:clean.emit(q,featured,it,out)
        nclaims+=len(k)
        x,s,g=events.records(r,r)
        t,c,m,y=from_receipts.gather(j,'prefix',g,r['events']);z,w=from_receipts.compress(j,'prefix',t,t,m,c)
        assert all(a[k]==d[k]for a,d in zip(s,w)for k in a),j
        assert x==z and g==y,j
        recorded=boundary_audit.Recorded(r)
        real=team.solve
        def solve(w,q,r,i,*a):
            w.s=i-1;return real(w,q,r,i,*a)
        def compare(path,obj,**kw):assert read(path)==obj,(j,path)
        assert not (D/'tip_review.json').exists()
        with patch.object(team,'solve',solve),patch.object(team,'put',compare),contextlib.redirect_stdout(io.StringIO()):
            returned=team.run(q,'prefix',recorded,recorded,OPTIONS)
            assert returned==b
        n+=1
    print('Warm-up only. Drafts matched',n,'requests',n*12,'originals reconstructed',nclaims)
if __name__=='__main__':test()
