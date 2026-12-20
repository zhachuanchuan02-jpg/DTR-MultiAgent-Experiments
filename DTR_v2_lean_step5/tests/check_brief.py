"""Read-only cross-check of manually typeset Gate 1 tables against sealed records."""
import csv, json, re
from decimal import Decimal
from pathlib import Path
R=Path(__file__).resolve().parents[1]
def load(name):return json.loads((R/'analysis'/f'{name}.json').read_text())
def rows(name):
    with (R/'analysis'/f'{name}.csv').open() as f:return list(csv.DictReader(f))
def check_brief():
    if not __debug__:raise RuntimeError('assertions required')
    brief=(R/'GATE1_BRIEF.md').read_text()
    progress=(R/'PROGRESS.md').read_text()
    tabs=[[cell.strip().replace('**','') for cell in line.strip('|').split('|')]
          for line in brief.splitlines() if line.startswith('|')]
    runs=rows('cost_by_arm')
    by={(r['q'],r['arm']):r for r in runs}
    diag={(r['id'],r['arm']):r for r in rows('path_diagnostics')}
    metrics={(r['id'],r['arm']):r for r in load('metrics')}
    prefixes={r[0]:r for r in tabs if len(r)==9 and r[1] in ("A","B","C") and re.fullmatch('[MF][0-9]+',r[0])}
    assert len(prefixes)==14
    indicators={'matched meter boundaries':'','allocated within posted windows':'†','includes pending':'‡'}
    def price(row):
        return format(Decimal(row['amount_cny']),'.4f')+indicators[row['basis']]
    for q,r in prefixes.items():
        k=(q,'prefix');w=by[k];d=diag[k];v=metrics[k]
        assert r[1:7]==[d['band'],str(v['first'] or '未解'),str(v['wins']),
                        d['private']+' / '+d['public'],d['length'],format(int(w['tokens']),',')],q
        assert Decimal(r[7])==Decimal(w['avg_s']) and r[8]==price(w),q
    arms=['on0','on2','on4','off0','off2','off4','placebo']
    stalled={i for i in prefixes if not metrics[i,'prefix']['solved']}
    suffix=[r for r in tabs if len(r)==9 and r[0] in stalled and r[1] not in ('A','B','C')]
    assert len(suffix)==len(stalled)==3
    for r in suffix:
        q=r[0];w=[by[q,a] for a in arms]
        assert r[1:8]==[price(s) for s in w] and Decimal(r[8])==sum(Decimal(s['amount_cny']) for s in w),q
        for a in arms:
            assert ('**'+price(by[q,a])+'**' in brief)==bool(metrics[q,a]['solved']),(q,a)
    planning=[r for r in tabs if len(r)==7 and r[0].isnumeric()]
    book={(r['candidates'],r['n']):r for r in rows('planning_only')}
    assert len(planning)==5
    for r in planning:
        ref=book['93',r[0]]
        for v,k in zip(r[1:],['repeats','requests_if_run','cumulative','to_250','to_270','to_300']):
            assert Decimal(v.replace(',','').replace('−','-'))==Decimal(ref[k]),(v,k)
    meter=load('account');plan=load('budget_plan')
    for doc in [progress,brief]:
        for s in [meter['opening'],meter['last'],format(meter['highwater_delta'],'.4f'),
                  format(meter['total_with_tail'],'.4f'),format(meter['total_tokens']['tokens'],','),
                  format(plan['guarded_gate'],'.2f'),format(plan['reference']['cumulative'],'.2f')]:
            assert s in doc,s
    assert meter['last_utc'] in (R/'docs/GATE1_DATA.md').read_text()
    for arm in ['prefix','suffix']:
        group=[d for (q,a),d in diag.items() if (a=='prefix')==(arm=='prefix')]
        sums=lambda k:sum(int(d[k]) for d in group)
        assert str(sums('repeat'))+'/'+str(sums('errors')) in brief
        assert str(sums('same'))+'/'+str(18*len(group)) in brief
        assert str(sums('private'))+'/'+str(12*len(group)) in brief
    print('Cross-checked 14 prefix rows, 21 arm prices and results, 5 planning rows, strict errors and meter.')
if __name__=='__main__':check_brief()
