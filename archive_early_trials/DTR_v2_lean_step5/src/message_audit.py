"""Observe the public channel separately from assertions of influence.
A TIP mentioning another seat is only a self-report. All references and
proof terms are attributed to the old board or to a new message.
"""
from evidence import *
from group_facts import read_csv
from statistics import mean
import numpy as np
def channels():
    qs,blocks=getruns()
    edges=read_csv('proof_dependencies.csv')
    bydest=defaultdict(list)
    for row in edges:
        if row['direct']=='1' and row['prior']=='1':
            bydest[row['id'],row['arm'],int(row['r']),int(row['seat'])].append(row)
    allrows=[];stats={}
    for q,d in blocks.items():
        for a,path in d.items():
            es=path['events'];old=d['prefix']['events'][-4:] if a!='prefix' else []
            for ix,e in enumerate(es):
                r=e['round'];seat=e['seat']
                prev=es[(ix//4-1)*4:(ix//4)*4] if ix>=4 else []
                peer=[c for c in prev if c['seat']!=seat and (a=='prefix' or not a.startswith('off'))]
                raw=readable(path,e);parts=parse(raw['content'])
                visible={k for k in e['public_in'] if k[-1]!=str(seat)}
                claimed={int(s) for s in re.findall(r'\bfrom seat\s*([1-4])\b',parts['tip'],re.I) if int(s)!=seat and r>1}
                real={m['seat'] for m in old+peer if m['seat']!=seat and m['tip'].strip()}
                mentions=set(re.findall(r'\bL[1-6][1-4]\b',parts['justify']+' '+parts['proof']))&visible
                subj=bydest[q,a,r,seat]
                cross=[item for item in subj if item['peer']=='1']
                self_edges=[item for item in subj if item['peer']=='0']
                require(all(t['from_id'] in visible for t in cross),'use of unavailable peer proof')
                fresh=[name for name in visible if int(name[1])>=4]
                if a.startswith('off'):require(not fresh and not peer,'new peer reference in no-message path')
                equivalent=sum(int(x['kind']=='lemma' and x['from_goal']==norm_prop(e['lemma_goal'])) for x in cross)
                allrows.append(dict(id=q,arm=a,r=r,seat=seat,card_size=e['card_n'],
                   tip_visible=int(bool(real)),current_cards=len(peer),any_public_lemma=int(bool(visible)),new_peer_lemma=int(bool(fresh)),
                   peer_claim=int(bool(claimed)),claim_with_prior_tip=int(bool(real&claimed)),mentioned=len(mentions),
                   mentioned_new=sum(int(t[1])>=4 for t in mentions),prior_self=len(self_edges),
                   reused_private=sum(x['public']=='0' for x in self_edges),private_in_full=sum(x['public']=='0' and x['kind']=='full' for x in self_edges),
                   peer_ref=len(cross),peer_ref_new=sum(int(t['from_id'][1])>=4 for t in cross),
                   peer_ref_same_surface=equivalent,peer_ref_in_full=sum(t['kind']=='full' for t in cross)))
    for name,check in [('prefix',lambda r:r['arm']=='prefix'),('stalled',lambda r:r['arm']=='prefix' and not blocks[r['id']]['prefix']['solved']),
                       ('suffix',lambda r:r['arm']!='prefix'),('on',lambda r:r['arm'].startswith('on')),('off',lambda r:r['arm'].startswith('off')),('placebo',lambda r:r['arm']=='placebo')]:
        s=[r for r in allrows if check(r)]
        if not s:continue
        stats[name]={k:sum(r[k] for r in s) for k in list(s[0])[5:]}
        stats[name].update(n=len(s),median_size=float(np.median([r['card_size'] for r in s])),p90_size=float(np.quantile([r['card_size'] for r in s],.9)),
           max_size=max(r['card_size'] for r in s),nonnull_tip_sources=sum(bool(r['tip_visible']) for r in s))
    put(ROOT/'analysis/public_channel.json',stats)
    write_table('public_channel.csv',allrows)
    for name,x in stats.items():
        print(name,'cases',x['n'],'claimed',x['peer_claim'],'with earlier tip',x['claim_with_prior_tip'],'proof references',x['peer_ref'],'to new',x['peer_ref_new'],'private ref',x['reused_private'])
if __name__=='__main__':channels()
