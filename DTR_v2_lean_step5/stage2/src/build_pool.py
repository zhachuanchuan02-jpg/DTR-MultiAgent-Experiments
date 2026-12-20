from inventory import *
from design import layout
def build(write=False):
    screening={x['id']:x for f in [D/'screen.jsonl',D/'screen2.jsonl'] for x in rows(f) if x['eligible']}
    new=[s.split() for s in (D/'selection.tsv').read_text().splitlines()]
    assert len(new)==79 and Counter(t[2][0]for t in new)==dict(F=60,M=19)
    assert set(q[2]for q in new)<=set(q['id']for q in inventory())
    out=[]
    for d,s,j,fam in [(subject[q['id']],'C',q['id'],q['family'])for q in reuse]+new:
        q=orig[j];r=screening[j]
        assert r['decl_sha']==q['decl_sha'] and set(r['tests'])==set(TRIVIAL)
        assert all(z['status']=='fail'for z in r['tests'].values())
        x=dict(q,type_hash=r['type_hash'],alpha_sha=sha(normal(q)),skeleton_sha=sha(normal(q,True)),stratum=s,domain=d,family=fam,split='stage2',origin='held-out' if j in subject else 'added')
        if j in subject:
            for k,v in next(t for t in reuse if t['id']==j).items():
                if k!='split':assert x[k]==v,(j,k)
        out.append(x)
    for key in ['id','family','decl_sha','type_hash','alpha_sha','skeleton_sha','raw_sha']:
        dupe=[k for k,v in Counter(z[key]for z in past+out).items()if v!=1]
        assert not dupe and len(out+past)==130,(key,dupe)
    des=layout(out)
    out=sorted(out,key=lambda q:(q['domain'],des['queues'][q['domain']].index(q['id'])))
    if write:
        put(D/'pool.json',out)
        with (D/'pool_manifest.csv').open('w') as f:
            w=csv.DictWriter(f,fieldnames=['rank_in_domain','id','domain','stratum','origin','source','src_name','family','decl_sha','type_hash','alpha_sha','skeleton_sha','raw_sha','binders','goal'],extrasaction='ignore')
            w.writeheader()
            for q in out:w.writerow(dict(q,rank_in_domain=des['queues'][q['domain']].index(q['id'])+1))
    return out
if __name__=='__main__':print(Counter((q['domain'],q['stratum']) for q in build(True)))
