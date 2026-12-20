"""Independently reconstruct private information and uses from frozen states and fresh kernel DAGs."""
from common import *
def run():
    root=AUDIT/'knowledge'
    tests={(x['p'],x['group']):x['tests'] for x in read(root/'groups.json')}
    lookup=read(root/'lookup.json')
    s=selection()
    cert={}
    for x in rows(AUDIT/'certified.jsonl'):
        p,a,ri,k=x['tag'].split('.')
        require((p,a,ri,k) not in cert,'duplicate fresh proof')
        cert[p,a,ri,k]=[v.removeprefix('DtrLemma') for v in x['deps']]
    @lru_cache(None)
    def trace(p,a,ri,kind):
        direct=cert[p,a,ri,kind]
        deps=set(direct)
        for v in direct:deps.update(trace(p,'prefix' if v[0]<'3' else a,v,'lemma'))
        return frozenset(deps)
    score={};detail=[];links=[];coverage=set()
    for repeat in (False,True):
        for base in ARMS:
            a=('rep_' if repeat else '')+base
            edges=Counter();tot=defaultdict(Counter)
            for p in s['repeated' if repeat else 'selected']:
                keys=s['allocation'][p]['mask_order'][:int(base[-1])]
                pre=read(DATA/'frozen'/(p+'.json'))['body']
                board=set().union(*(set(z['facts']) for z in pre['board']))
                own={k[1:]:v for z in pre['priv'] for k,v in z['own'].items()}
                require(all((p,'prefix',ri,'lemma') in cert for ri in own),'unknown private proof')
                by=defaultdict(set);shared=set();announced=set()
                for i,f in own.items():
                    if p not in lookup:
                        require(f['share'],'missing private family');continue
                    g=lookup[p][f['goal']]
                    if f['share']:shared.add(g)
                    else:by[g].add(i)
                    if 'L'+i in board:announced.add(g)
                valid=[]
                for r in range(3,6):
                    facts={e['seat']:e['lemma_goal'] for e in read(folder(p,a)/(str(r)+'.json'))['body']['events']}
                    for seat in S:
                        ri=str(r)+str(seat)
                        for kind in ('full','lemma'):
                            tag=(p,a,ri,kind)
                            if tag not in cert:continue
                            for src in cert[tag]:
                                if src[1]==ri[1]:continue
                                fresh=src[0]>='3'
                                require(not fresh or base.startswith('on'),'post-freeze edge in off condition')
                                edges['peer']+=1;edges['new' if fresh else 'frozen']+=1
                                if fresh and kind=='full':edges['new_full']+=1
                                links.append((p,a,r,seat,kind,'L'+src,int(fresh)))
                            valid.append((r,seat,kind,set(cert[tag]),trace(*tag),facts[seat]))
                earliest=min([r for r,_,kind,*_ in valid if kind=='full'] or [6])
                for g,src in by.items():
                    coverage.add((p,g))
                    if g in announced:continue
                    steps=tests[p,g]
                    eligible=g not in shared
                    if eligible:
                        require(steps and (any(t['ok'] for t in steps) or len(steps)==10*len(src)),'incomplete negative controls')
                    strict=eligible and all(not (t['ok'] or t['uncertain']) for t in steps)
                    accessible=any(int(x[1]) not in keys for x in src)
                    hits=[row for row in valid if src.intersection(row[4])]
                    good=[row for row in hits if row[2]=='full' or lookup[p][row[5]]!=g]
                    require(not hits or accessible,'access contradiction')
                    values=(int(accessible),int(bool(good)),int(any(row[3]&src for row in good)),
                           int(any(z[2]=='full' for z in good)),int(any(z[0]==earliest and z[2]=='full' for z in good)),len(hits))
                    detail.append((p,a,g,int(strict),int(eligible),*values))
                    for level,keep in zip(('outside','never_public','strict'),(True,eligible,strict)):
                        if keep:tot[level].update(dict(zip(('groups','accessible','used','direct','full','first','hits'),(1,*values))))
            for level in ('outside','never_public','strict'):
                score[a+'/'+level]={k:tot[level][k] for k in ['groups','accessible','used','direct','full','first','hits']}
            score[a+'/edges']={k:edges[k] for k in ('peer','frozen','new','new_full')}
    require(coverage==set(tests),'controls coverage')
    put(AUDIT/'knowledgeB.json',score)
    for file,data in (('knowledge_opportunities',detail),('cross_seat_dependencies',links)):
        actual=sorted(tuple(map(str,z)) for z in data)
        other=sorted(tuple(x.values()) for x in csvrows(ANA/(file+'.csv')))
        require(actual==other,'different micro record '+file)
    put(AUDIT/'knowledge_micro.json',dict(pairs=len(detail),edges=len(links),checked_groups=len(coverage),differences=0))
    signal('B knowledge',len(detail),len(links))
if __name__=='__main__':run()
