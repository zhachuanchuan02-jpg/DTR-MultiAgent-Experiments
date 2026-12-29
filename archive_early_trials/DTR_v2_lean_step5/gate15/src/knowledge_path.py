"""Descriptive diagnostics for a fixed prompt. No changes to eligibility, replays or gates."""
from common import *
from team import parse
from verifier import REF
from collections import Counter
from itertools import groupby
from statistics import median
from pathlib import Path
import csv,sys
A=ROOT/'analysis'
def grade(e):
    l=e.get('lemma')
    if not l:return 'no_pair'
    if l['ok']:return 'public' if e['shared'] else 'private'
    err=l['error']
    if err=='identical to target':return 'identical'
    if err.startswith('safety:'):return 'safety'
    if err.startswith('statement:'):return 'statement'
    return 'proof'
def tabulate(partial):
    ids=read(ROOT/'data/inspection.json');plan=read(ROOT/'data/gate15_plan.json')
    rows=[]
    for j in plan['order']:
        arms=['prefix']+([] if partial or j not in ids else plan['order_by_id'][j])
        for a in arms:
            run=read(ROOT/'logs/runs'/j/(a+'.json'))
            for e in run['events']:
                l=e['lemma'] or {}
                reason=e['full'].get('error','')
                blocker='none'
                if reason.startswith('safety:'):
                    blocker='safety'
                    if reason=='safety: unknown or invisible lemma':
                        t=e['round'];i=e['seat'];alias='L'+str(t)+str(i);rr=t if a=='prefix' else t-3
                        rec=read(ROOT/'logs/calls'/j/a/f'{rr}.{i}.json')
                        proof=parse(rec['content'])['proof']
                        missing={m[0] for m in REF.finditer(proof)}-set(e['visible_in'])
                        if l.get('ok'):missing.discard(alias)
                        assert missing
                        blocker='self_rejected' if missing=={alias} and l and not l['ok'] else 'unavailable'
                rows.append(dict(question=j,arm=a,full_blocker=blocker,stage='pre' if a=='prefix' else 'post',enrolled=j in ids,r=e['round'],
                   seat=e['seat'],status=grade(e),full=int(e['verified']),length=int(e['finish']=='length'),has_claim=int(bool(e['lemma_goal'])),
                   unknown=int('lean.unknownIdentifier' in l.get('error','')),first_line=(l.get('error','').splitlines() or [''])[0][:185]))
    def agg(z):
        z=list(z)
        c=Counter(r['status'] for r in z)
        return dict(calls=len(z),pairs=len(z)-c['no_pair'],**{k:c[k] for k in ('no_pair','identical','safety','statement','proof','private','public')},
            accepted=c['private']+c['public'],unknown_statement=sum(r['unknown'] for r in z if r['status']=='statement'),
            any_full=sum(r['full'] for r in z),truncated=sum(r['length'] for r in z))
    def where(**kw):return [r for r in rows if all(r[k]==v for k,v in kw.items())]
    labels=[('八题前缀',{'stage':'pre'}),('前缀已解',{'stage':'pre','enrolled':False}),('前缀未解',{'stage':'pre','enrolled':True})]
    labels += [('未解 R'+str(i),{'r':i,'enrolled':True}) for i in (1,2,3)]
    labels += [(q+' 前缀',{'stage':'pre','question':q}) for q in ids]
    if not partial:
        labels += [('全部后缀',{'stage':'post'})]+[(q+' 后缀',{'stage':'post','question':q}) for q in ids]
    counts={s:agg(where(**p)) for s,p in labels}
    for v in counts.values():
        assert v['calls']==v['no_pair']+v['pairs']
        assert v['pairs']==v['identical']+v['safety']+v['statement']+v['proof']+v['accepted']
    if partial:
        for k,v in list(counts.items())[:6]:print(k,' '.join(str(v[c]) for c in ('calls','pairs','identical','safety','statement','proof','private','public','unknown_statement')))
        return
    with (A/'lemma_path.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    t=read(A/'summary.json');groups=read(A/'semantic_groups.json')
    for label,tag in [('八题前缀','prefix'),('前缀未解','selected_pre'),('全部后缀','suffix')]:
        g=counts[label]
        assert g['calls']==t[tag]['calls'] and g['accepted']==t[tag]['lemmas'] and g['any_full']==t[tag]['full']
    cases=[x for x in groups['snapshots'] if x['selected']]
    groups=[(q['id'],g) for q in cases for g in q['grouped'] if g['private']]
    frozen=[(q,g) for q,g in groups if g['frozen_only']]
    exclusive=[(q,g) for q,g in frozen if len(g['owners'])==1]
    new=[(q,g) for q,g in frozen if min(int(a[1]) for a in g['private'])==3]
    # Each team contributes one six-dimensional vector of binary outcomes.
    raw={q:{a:int(read(ROOT/'logs/runs'/q/(a+'.json'))['solved']) for a in plan['arms']} for q in ids}
    omit={q:dict(hits=sum(sum(d.values()) for j,d in raw.items() if j!=q),arms=6*(len(ids)-1),
                   solved_questions=sum(int(any(d.values())) for j,d in raw.items() if j!=q)) for q in ids}
    assert sum(sum(d.values()) for d in raw.values())==t['suffix']['solved']
    screening=read(A/'private_tactics.json')
    solves={(s['id'],s['alias']):s['solves'] for s in screening['results']}
    retained=[(q,g) for q,g in frozen if all(not solves[q,k] for k in g['private'])]
    st=dict(calls=len(rows),blocked={stage:dict(Counter(t['full_blocker'] for t in rows if t['stage']==stage)) for stage in ['pre','post']},paths=counts,groups=len(groups),frozen=len(frozen),sole_holder=len(exclusive),
      frozen_first_observed_r3=len(new),survive_tactics=len(retained),outcomes=raw,leave_one_question_out=omit)
    put(A/'signal.json',st)
    print('signal',len(rows),len(frozen),len(exclusive),len(new),len(retained),omit)
if __name__=='__main__':tabulate('--prefix' in sys.argv)
