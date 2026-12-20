"""Read terminal round only, or seal a per-seat decision prior to replay.
Do not consult suffix outcomes or proof success when masking tips.
"""
from pilot import selected,draft_path,DSET
from common import *
import sys,csv
def display(ids):
    qs,p=selected()
    for q in qs:
        if ids and q['id'] not in ids or not draft_path(q).exists():continue
        d=read(draft_path(q));print(q['id'])
        for e in d['events'][8:]:
            print(str(e['seat'])+' F:',e['lemma_goal'][:365])
            print('  T:',e['tip'][:740].replace('\n',' '))
def review():
    qs,p=selected()
    report={}
    require(not (DSET/'inspection.json').exists(),'timing')
    with (DSET/'tip_decisions.tsv').open() as f: decisions=list(csv.DictReader(f,delimiter='\t'))
    require([r['id'] for r in decisions]==p['order'],'review every prefix')
    for q,row in zip(qs,decisions):
        d=read(draft_path(q));i=q['id']
        z=[] if row['remove']=='-' else [int(a) for a in row['remove'].split(',')]
        require(z==sorted(set(z)) and set(z)<={1,2,3,4} and len(row['reason'])>3,'decision')
        report[i]=dict(sha=sha(d),withhold=z,reason=row['reason'],seats=[dict(seat=e['seat'],tip_sha=sha(e['tip']),fact_sha=sha(e['lemma_goal'])) for e in d['events'][8:]])
    require(not any(x.parent.name!='prefix' for x in (ROOT/'logs/calls').glob('*/*/*.json')),'late decision')
    put(DSET/'tip_review.json',report,locked=True)
    print('reviewed',len(report),'withheld',sum(len(x['withhold']) for x in report.values()))
if __name__=='__main__':
    if sys.argv[1]=='review':review()
    elif sys.argv[1]=='view':display(sys.argv[2:])
