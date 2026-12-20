"""Count eligible group x branch opportunities from checked proof objects, not names in prose."""
from evidence import write_table,dependencies,norm_prop
from common import *
import csv,sys
A=ROOT/'analysis'
D=ROOT/'data'
def proposals():
    pre=read(A/'semantic_groups.json')
    out={};eligible=[]
    for case in pre['snapshots']:
        if not case['selected']:continue
        q=case['id'];p=ROOT/'logs/runs'/q
        for f in sorted(p.glob('*.json')):
            if f.stem=='prefix':continue
            arm=read(f);assert len(arm['events'])==12
            assert arm['origin']==case['hash']
            for g in case['grouped']:
                if not g['private']:continue
                sources=set(g['private'])
                live=sorted(i for i in g['owners'] if i not in arm['reset'])
                key=q+'.'+f.stem+'.'+g['group']
                tags=[]
                for e in arm['events']:
                    for kind in ('full','lemma'):
                        v=e.get(kind)
                        if not v or not v['ok']:continue
                        use=sorted(dependencies(v)&sources)
                        if not use:continue
                        assert live and all(int(s[-1]) in live for s in use)
                        assert e['seat'] in live and all(int(s[-1])==e['seat'] for s in use)
                        target=v['items'][-1]['goal']
                        tag=key+'.'+str(e['round'])+'.'+str(e['seat'])+'.'+kind
                        assert tag not in out
                        tags.append(tag)
                        out[tag]=dict(event=tag,kind=kind,deps=','.join(use),direct=','.join(sorted(set(v['semantic'])&sources)),
                             source=' // '.join(a['goal'] for a in v['items'] if a['name'].replace('DtrLemma','L') in use),
                             target=target,source_sha=v['source_sha'])
                eligible.append(dict(question=q,arm=f.stem,group=g['group'],status=g['status'],
                       seats=','.join(map(str,g['owners'])),kept=','.join(map(str,live)),accessible=int(bool(live)),raw_links=len(tags),
                       strict=g['unique'],frozen=g['frozen_only'],events=tags))
    return out,eligible
def measure(check=False):
    edges,opps=proposals()
    fields=['event','kind','deps','direct','source','target','source_sha']
    write_table('reuse_candidates.csv',list(edges.values()),fields)
    if not check:
        print('candidate reuse links',len(edges),'eligible group-arm pairs including non-exclusive',len(opps))
        return
    decisions={r['event']:r for r in csv.DictReader((D/'reuse_review.tsv').open(),delimiter='\t')}
    require(set(decisions)==set(edges),'review not complete')
    for k,v in decisions.items():
        require(v['advance'] in ('0','1') and len(v['reason'])>=3,'review missing')
        if edges[k]['kind']=='full':require(v['advance']=='1','verified full proof')
    for o in opps:
        tags=o['events']
        o['full']=int(any(edges[k]['kind']=='full' for k in tags))
        o['advances']=int(any(decisions[k]['advance']=='1' for k in tags))
        o['events']=','.join(tags)
        assert o['full']<=o['advances']<=o['accessible']
    def metric(L):
        n=len(L);y=sum(x['advances'] for x in L);full=sum(x['full'] for x in L)
        avail=sum(x['accessible'] for x in L)
        return dict(denominator=n,numerator=y,full=full,accessible=avail,VLR=y/n if n else None,
            conditional_VLR=y/avail if avail else None,raw=sum(int(x['raw_links']>0) for x in L))
    # Additional stricter sensitivity check. It never rewrites the frozen group labels.
    screening=read(A/'private_tactics.json')
    trivial={(s['id'],s['group']) for s in screening['results'] if s['solves']}
    for o in opps:
        o['hard']=int(o['frozen'] and (o['question'],o['group']) not in trivial)
    labels=['on0','on2','on4','off0','off2','off4']
    summary={}
    for key in ['strict','frozen','hard','all_private']:
        z=[o for o in opps if key=='all_private' or o[key]]
        summary[key]=dict(overall=metric(z),by_arm={k:metric([x for x in z if x['arm']==k]) for k in labels})
    write_table('reuse_opportunities.csv',opps,['question','arm','group','status','seats','kept','accessible','raw_links','strict','frozen','hard','events','full','advances'])
    put(A/'vlr.json',summary)
    for k,v in summary.items():print(k,v['overall'])
if __name__=='__main__':measure('--reviewed' in sys.argv)
