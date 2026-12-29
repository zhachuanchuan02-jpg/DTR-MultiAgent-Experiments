from run_t7_tip_only_ds import *
rows=cohort()
for q,s in rows:
    d=out/q['id']
    r2=p.history(d,s)
    for i in p.SEATS:
        x=p.request_data(q,T,3,i,[],s,r2)
        for a in (B,F,O):
            assert x==p.request_data(q,a,3,i,[],s,r2)
            assert (canonical(x[0])+'\n').encode()==(d/a/f'r3s{i}.input').read_bytes()
        reply=d/B/f'r3s{i}.reply'
        assert transport(reply,x[0]['prompt'])==read(reply)
    for r in (4,5):
        prev=[({},p.blank(),dict(seat=j,tip=f'UNIQUE_TIP_{j}',facts={f'L{r-1}{j}':dict(goal=f'UNIQUE_FACT_{j}')})) for j in p.SEATS]
        for tip in ('UNIQUE_TIP_1',''):
            prev[0][2]['tip']=tip
            for i in p.SEATS:
                def req(a):return p.request_data(q,a,r,i,prev,s,r2)
                x=req(T)
                if i==1:
                    for a in (B,F,O):
                        assert x==req(a) and x[0]['prompt'].encode()==req(a)[0]['prompt'].encode()
                    continue
                data,vis,pub,_,_=x
                expected=[c for _,_,c in prev[1:] if c['seat']!=i]
                assert state(T,r,i,prev,s,r2)[1]==([dict(seat=1,tip=tip,facts={})] if tip else [])+expected
                assert set(vis)==pub==set(data['visible'])==set().union(*(c['facts'] for c in expected))
                assert 'UNIQUE_FACT_1' not in data['prompt']
                assert all(p.card_text(c) in data['prompt'] for c in expected)
                if tip:assert tip in data['prompt'] and 1 in data['peers']
                else:assert x==req(O) and 1 not in data['peers']
print('PASS 100 frozen r3, cached replies, r4-5 all seats, empty TIP')
data={a:[score(q,s,a) for q,s in rows] for a in p.ARMS}
data[T]=data[O]
assert '交互' in render(data) and flip([1,1])==.5
print('PASS four-arm receipts and mock report',p.lean_version())
