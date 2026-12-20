"""VLR cross-check from CLI inspections and prior named theorems only, without
the online dependency extraction, event parser or the first group counter."""
from pathlib import Path
import csv,json,hashlib,re,collections,functools
R=Path(__file__).resolve().parents[1]
def read(s):return json.loads((R/s).read_bytes())
def table(s):
    with (R/s).open() as f:return list(csv.DictReader(f,delimiter='\t' if s.endswith('tsv') else ','))
def main():
    assert __debug__ and read('../GATE1_5_CLOSED')['closed']
    trace=read('analysis/trace_audit.json')
    assert trace['ok'] and trace['observed']==trace['expected']
    assert hashlib.sha256((R/'logs/Gate15Trace.log').read_bytes()).hexdigest()==trace['log_sha']
    ax=read('analysis/Gate15Audit.json');assert ax['ok']
    keys={v['event'] for v in ax['items']}
    assert set(trace['independent'])<=keys
    graph={k:[] for k in keys}
    for k,names in trace['independent'].items():
        q,a,r,i,kind=k.split('_')
        for name in names:
            j=re.fullmatch('Trace'+re.escape(k)+r'\.DtrLemma([1-6])([1-4])',name)
            assert j
            t,u=j.groups()
            assert t<r or (t==r and u==i and kind=='full')
            key=f"{q}_{'prefix' if int(t)<4 else a}_{t}_{u}_lemma"
            assert key in graph
            graph[k].append(key)
    @functools.lru_cache(None)
    def predecessors(k):
        return set(graph[k]).union(*(predecessors(v) for v in graph[k]))
    expected=set()
    for k in keys:
        q,a,r,i,kind=k.split('_')
        for origin in predecessors(k):
            j,b,t,u,label=origin.split('_')
            assert q==j and label=='lemma' and (a==b or b=='prefix')
            expected.add((q,a,r,i,kind,'L'+t+u))
    observed={(x['id'],x['arm'],x['r'],x['seat'],x['kind'],x['from_id']) for x in table('analysis/proof_dependencies.csv')}
    assert expected==observed
    selected=set(read('data/inspection.json'))
    pts=read('data/gate15_plan.json');original=read('analysis/vlr.json')
    private=collections.defaultdict(set)
    status={(v['id'],v['group']):v['status'] for v in table('data/semantics.tsv')}
    for x in table('analysis/prefix_facts.csv'):
        if x['id'] in selected and x['public']=='0':
            private[x['id'],x['group']].add(x['alias'])
    trivial={(x['id'],x['group']) for x in read('analysis/private_tactics.json')['results'] if x['solves']}
    choices={x['event']:x['advance']=='1' for x in table('data/reuse_review.tsv')}
    checklist=set();opps=[];timing=[]
    wins=collections.defaultdict(list)
    for k in keys:
        q,a,r,i,kind=k.split('_')
        if kind=='full':wins[q,a].append(int(r))
    for (q,g),aliases in private.items():
        for arm in pts['arms']:
            mask={'0':[],'2':pts['reset_map'][q],'4':[1,2,3,4]}[arm[-1]]
            left=any(int(n[-1]) not in mask for n in aliases)
            used=set()
            for j,a,r,i,kind,k in expected:
                if j==q and a==arm and k in aliases:
                    assert int(k[-1]) not in mask and i==k[-1]
                    used.add('.'.join([q,a,g,r,i,kind]))
            checklist|=used
            hits=[u for u in used if choices[u]]
            for u in sorted(used):
                j,v,p,t,i,kind=u.split('.')
                first=min(wins[j,v],default=None)
                timing.append(dict(event=u,approved=choices[u],first=first,
                    relation=('no win' if not first else 'before' if int(t)<first else 'at' if int(t)==first else 'later'),
                    full_at_first=bool(kind=='full' and first==int(t) and choices[u])))
            frozen=status[q,g] in ('unique','earlier')
            opps.append(dict(arm=arm,all_private=True,frozen=frozen,strict=status[q,g]=='unique',hard=frozen and (q,g) not in trivial,
                         eligible=left,used=bool(hits),raw=bool(used),full=any(k.endswith('full') for k in hits)))
    assert checklist==set(choices)
    n=0;overall={}
    for sample in ('strict','frozen','hard','all_private'):
        for label in ['all']+pts['arms']:
            z=[t for t in opps if t[sample] and (label=='all' or t['arm']==label)]
            denom=len(z);acc=sum(o['eligible'] for o in z);num=sum(o['used'] for o in z)
            v=dict(denominator=denom,accessible=acc,numerator=num,VLR=num/denom if denom else None,
                  conditional_VLR=num/acc if acc else None,raw=sum(o['raw'] for o in z),full=sum(o['full'] for o in z))
            primary=original[sample]['overall'] if label=='all' else original[sample]['by_arm'][label]
            assert v==primary,(sample,label)
            n+=1
            if label=='all':overall[sample]=v
    result=dict(checked=True,verified=len(keys),dependency_links=len(expected),opportunities=len(opps),
                 candidate_events=len(choices),tables=n,overall=overall,chronology=timing)
    (R/'analysis/link_check.json').write_text(json.dumps(result,indent=2)+'\n')
    print('VLR from direct CLI proof traces',len(expected),'closure edges',n,'tables matched')
if __name__=='__main__':main()
