"""Count successful proof-term use at most once per eligible private group and actual replay.
Blind review is indexed by the new proposition, with arm, dose and success omitted."""
from design import *
from tables import write_csv
from functools import lru_cache
import csv,sys
NOTE=D/'reuse_review.tsv'
def labels():
    if not NOTE.exists():return {}
    with NOTE.open()as f:rows_=list(csv.reader(f,delimiter='\t'))
    assert all(len(s)==3 and s[1]in ('0','1')and len(s[2])>3 for s in rows_)
    v={k:(int(y),r)for k,y,r in rows_}
    assert len(v)==len(rows_)
    return v
def norm(s):return ''.join(s.split())
def gather(cases,groups,graph,review=None):
    result=[];needed={};edges=[]
    def measure(id,arm,x):
        pre=read(LOG/'runs'/id/'prefix.json');trial=read(LOG/'runs'/id/(arm+'.json'))
        group=x['group'];aliases=set(x['aliases'].split(','));live=sorted(set(x['holders'])-set(trial['reset']))
        sources=[e['lemma_goal']for e in pre['events']if 'L%d%d'%(e['round'],e['seat'])in aliases]
        assert len(sources)==len(aliases)
        @lru_cache(None)
        def ancestors(key):
            out=set()
            for name in graph[key]:
                when=arm if int(name[1])>=4 else 'prefix'
                out.add(name)
                out.update(ancestors(f'{id}_{when}_{name[1]}_{name[2]}_lemma'))
            return out
        promoted=full=first=direct=count=0
        earliest=min([e['round']for e in trial['events']if e['verified']]+[99])
        for e in trial['events']:
            for kind in ['lemma','full']:
                if not(e[kind]or{}).get('ok'):continue
                key=f"{id}_{arm}_{e['round']}_{e['seat']}_{kind}"
                used=ancestors(key)&aliases
                if not used:continue
                count+=1
                assert live and all(int(k[-1])==e['seat']and e['seat']in live for k in used)
                target=e[kind]['items'][-1]['goal'];eid=sha([id,group,norm(target)])[:18]
                isdirect=int(bool(set(graph[key])&aliases))
                useful=0
                if kind=='full':useful=1
                elif norm(target)not in map(norm,sources):
                    needed[eid]=dict(id=id,group=group,source=' // '.join(sources),target=target)
                    if review is not None:useful=review[eid][0]
                promoted|=useful;direct|=isdirect*useful
                full|=int(kind=='full');first|=int(kind=='full'and e['round']==earliest)
                edges.append(dict(event=key,group=group,via=sorted(used),direct=isdirect,advance=useful,target_fingerprint=eid))
        return dict(q=id,arm=arm,group=group,board_outside=1,never_public=int(x['never_public']),strict=int(x['strict']),
            holders=x['holders'],accessible=int(bool(live)),raw=count,used=promoted,used_direct=direct,full=full,first=first)
    for id,a in cases:
        if a=='prefix':continue
        for g in groups:
            if g['id']==id and g['board_outside']:result.append(measure(id,a,g))
    if review is not None:assert set(review)==set(needed)
    return result,edges,needed
def run(view=False):
    graph=read(A/'event_score.json')['links']
    notes=labels()
    ops,edges,need=gather(read(D/'split.json')['order'],read(D/'groups.json'),graph,None if view else notes)
    if view:
        put(A/'blind_reuse_candidates.json',need)
        remaining=[(d,k)for d,k in sorted(need.items())if d not in notes]
        for h,z in remaining[:12]:print(h,z['id'],z['source'],'=>',z['target'])
        print('to review',len(remaining),'of',len(need));return
    write_csv(A/'reuse_opportunities.csv',ops,['q','arm','group','board_outside','never_public','strict','holders','accessible','raw','used','used_direct','full','first'])
    write_csv(A/'dependency_edges.csv',edges,['event','group','via','direct','advance','target_fingerprint'])
    put(A/'event_use.json',dict(ops=ops,edges=edges))
    print('A opportunities',len(ops),'citation edges',len(edges))
if __name__=='__main__':run('--view'in sys.argv)
