"""Bottom-up reconstruction from compiler constants. No online group counter."""
from rawcodec import *
from collections import defaultdict
import csv
def read(file):return read_json(B/file)
def main():
    audit=read('analysis/Stage2Audit.json');assert audit['ok']
    grouping=defaultdict(list)
    tactical={(k['id'],k['alias']):k for k in read('analysis/private_tactics.json')['items']}
    with (B/'data/semantics.tsv').open()as f:
        for g in csv.DictReader(f,delimiter='\t'):
            if g['status']in ('private','earlier'):grouping[g['id']].append(g)
    notes={}
    folder=B/'data/reuse_review.tsv'
    if folder.exists():
        with folder.open()as f:
            for k,n,why in csv.reader(f,delimiter='\t'):notes[k]=int(n)
    closure={};used=defaultdict(list)
    for x in audit['items']:
        q,a,t,i,kind=x['event'].split('_')
        direct=set(x['semantic']);dependencies=set(direct)
        for ident in direct:
            alias=q,('prefix' if ident[1]<'4'else a),ident
            dependencies|=closure[alias]
        if kind=='lemma':closure[q,a,'L'+t+i]=dependencies
        if a!='prefix':used[q,a].append((t,i,kind,direct,dependencies,x))
    outcomes=[];edges=[]
    for q,a in read('data/split.json')['order']:
        wins=[t for t,i,k,*_ in used[q,a]if k=='full']
        order=read('data/assign/'+q+'.json')['mask_order'];kept=set(order[int(a[-1]):])
        for g in grouping[q]:
            names=set(g['aliases'].split(','));s=g['group'];holders=sorted({int(w[-1])for w in names})
            source={''.join(decode(raw(q,'prefix',int(v[1]),int(v[2]))['content'])['fact'].split())for v in names}
            active=bool(kept.intersection(holders));links=[]
            for t,i,k,d,h,entry in used[q,a]:
                z=sorted(h.intersection(names))
                if not z:continue
                assert int(i)in kept and int(i)in holders
                target=read('data/assign/'+q+'.json')
                if k=='lemma':proposition=decode(raw(q,a,int(t),int(i))['content'])['fact']
                else:proposition=next(v['goal'] for v in read('data/pool.json')if v['id']==q)
                assert digest(proposition)==entry['goal_sha']
                norm=''.join(proposition.split())
                f=digest(json.dumps([q,s,norm],ensure_ascii=False,separators=(',',':')))[:18]
                advanced=1 if k=='full' else (0 if norm in source else notes[f])
                immediate=int(bool(d&names))
                links.append((immediate,advanced,k=='full',k=='full'and t==min(wins)))
                edges.append(dict(event=entry['event'],group=s,via=z,direct=immediate,advance=advanced,target_fingerprint=f))
            historic=g['status']=='private'
            hard=historic and all(not tactical[q,n]['unclear']and not tactical[q,n]['hits']for n in names)
            outcomes.append(dict(q=q,arm=a,group=s,board_outside=1,never_public=int(historic),strict=int(hard),holders=holders,accessible=int(active),raw=len(links),
                used=int(any(v[1]for v in links)),used_direct=int(any(v[0]and v[1]for v in links)),full=int(any(v[2]for v in links)),first=int(any(v[3]for v in links))))
    (B/'analysis/receipt_use.json').write_text(json.dumps(dict(ops=outcomes,edges=edges),ensure_ascii=False,sort_keys=True,separators=(',',':'))+'\n')
    print('B opportunities',len(outcomes),'citation edges',len(edges))
if __name__=='__main__':main()
