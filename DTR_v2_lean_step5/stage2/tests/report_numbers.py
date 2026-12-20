"""Read-only release check. Extract counts from clean Lean receipts and check the printed tables."""
import csv, json, math
from collections import Counter
from pathlib import Path
from decimal import Decimal

ROOT=Path(__file__).resolve().parents[1]
A=ROOT/'analysis'
def read_table(name):
    with (A/name).open(newline='') as stream:
        return list(csv.DictReader(stream))
def report_rows(text):
    return [[x.replace('**','').strip() for x in line.strip('|').split('|')]
            for line in text.splitlines() if line.startswith('|') and '---' not in line]
def check():
    report=(ROOT.parent/'STAGE2_REPORT.md').read_text()
    prior=(ROOT.parent/'PRIOR_WHOM_WHEN.md').read_text()
    lines=report_rows(report)
    notes=report_rows(prior)
    sel=json.loads((ROOT/'data/selected.json').read_text())
    pool=read_table('../data/pool_manifest.csv')
    byid={x['id']:x for x in pool}
    assert len(byid)==108
    for field in ['id','family','decl_sha','type_hash','alpha_sha','skeleton_sha']:
        assert len({x[field] for x in pool})==108
    for dom in ['alg','num','dis','fun']:
        assert Counter(r['stratum'] for r in pool if r['domain']==dom)=={'C':17,'B+':10}
    keys=('on0','on1','on2','on3','on4','off0','off2','off4')
    families=read_table('family_outcomes.csv')
    assert [t['id'] for t in sel]==[t['id'] for t in families]
    receipts=json.loads((A/'Stage2Audit.json').read_text())['items']
    solved=set()
    for item in receipts:
        q,a,r,i,kind=item['event'].split('_')
        assert item['decl_sha']==byid[q]['decl_sha']
        assert int(r) in (range(1,4) if a=='prefix' else range(4,7))
        if kind=='full':solved.add((q,a))
    assert Counter(x['event'].split('_')[-1] for x in receipts)=={'lemma':2010,'full':390}
    assert sum(k=='prefix' for _,k in solved)==34
    repeats=[f for f in families if f['ron0']!='']
    found=0
    for f in families:
        assert (f['id'],'prefix') not in solved
        for a in keys:
            for k in [a,'r'+a]:
                if k[0]=='r' and not f['ron0']:
                    assert f[k]==''
                    continue
                found+=1
                assert int(f[k])==int((f['id'],k) in solved)
    assert found==384
    flips=0
    repeat_lines={x[0]:list(map(int,x[1:])) for x in lines if len(x)==9 and '/12' in x[0]}
    metrics={x['metric']:x for x in read_table('intervals.csv')}
    for j,k in enumerate(keys):
        count=sum(int(x[k])for x in families)
        direction='开' if k.startswith('on')else '关'
        row,=[r for r in lines if len(r)==6 and r[:2]==[direction,k[-1]]]
        assert row[2]==f'{count}/36'
        pp=metrics['P.'+k]
        assert row[3]=='{:.2f}% [{:.2f}, {:.2f}]'.format(*(float(pp[t])*100 for t in ['mean','lo','hi']))
        assert repeat_lines['原块解出 /12'][j]==sum(int(f[k])for f in repeats)
        assert repeat_lines['重采解出 /12'][j]==sum(int(f['r'+k])for f in repeats)
        nflip=sum(f[k]!=f['r'+k]for f in repeats)
        assert nflip==repeat_lines['翻转 /12'][j]
        flips+=nflip
        row,=[r for r in lines if len(r)==7 and r[0]==direction+' '+k[-1]]
        val=[float(metrics[k+'.'+t]['mean']) for t in ['err_hits','same','diversity_sum','tactics']]
        assert row[1:5]==[f'{val[0]:.2%}',f'{val[1]:.2%}',f'{val[2]:.2f}',f'{val[3]:.2f}'], (k,row,val)
        assert list(map(int,row[5:]))==[int(float(metrics[k+'.'+t]['num']))for t in ('facts','peer_new')]
    assert flips==9
    for k in ('0','4'):
        v=sum(int(t['on2'])-int(t['on'+k])-int(t['off2'])+int(t['off'+k]) for t in families)
        assert math.isclose(v/36,float(metrics['Gamma2'+k]['mean']),abs_tol=1e-12)
    opportunities=read_table('reuse_opportunities.csv')
    for col,want in [('board_outside',(112,58,0)),('never_public',(24,18,0)),('strict',(24,18,0))]:
        subset=[r for r in opportunities if r['arm'] in keys and int(r[col])]
        assert (len(subset),sum(int(r['accessible'])for r in subset),sum(int(r['used'])for r in subset))==want
        assert f'0/{want[0]} | 0/{want[1]}' in report
    counts=Counter()
    for t in read_table('calls.csv'):
        for k in ('input','cache','output','reasoning','tokens'):counts[k]+=int(t[k])
    assert counts['tokens']==counts['input']+counts['cache']+counts['output']==14443129
    assert all(f'{v:,}' in report for v in counts.values())
    funds=json.loads((A/'account.json').read_text(),parse_float=Decimal)
    assert funds['confirmed_cny']+funds['previous_project']==funds['project_peak']
    assert f"{270-funds['project_guarded']:.4f}" in report and f"{270-funds['project_guarded']:.4f}" in prior
    raw=[t for t in read_table('prior/decisions.csv')if t['draw']=='main']
    assert [sum(int(t[k])for t in raw)for k in ['trigger','keep','adaptive','half']]==[10,6,8,9]
    for t in raw:
        assert t['adaptive']==t['half' if int(t['trigger']) else 'keep']
        assert all(int(t[k])==int((t['q'],a)in solved) for k,a in [('keep','on0'),('half','on2'),('clear','on4')])
    w=[float(t['weight'])for t in raw]
    assert sum(w)==57 and sum(a*int(t['half']) for a,t in zip(w,raw))==12
    assert f'{sum(w)**2/sum(x*x for x in w):.2f}' in prior
    fit=json.loads((A/'prior/prior.json').read_text())['models']
    lookup={(x['model'],x['comm']):x for x in fit}
    vals=[[x for x in r[1:]]for r in notes if len(r)==5 and all('.' in x for x in r[1:])]
    assert len(vals)==8
    for j,model in enumerate(['role','recurrence','truncated','facts','log_code','stall','peer_errors','joint']):
        numbers=[lookup[model,c][name]['mean']for c in ('off','on')for name in ('mse_reduction','rep_reduction')]
        assert vals[j]==[f'{z:+.6f}'.replace('-','−')for z in numbers]
    return dict(cells=found,flips=flips,models=len(lookup),release_verified=True)
if __name__=='__main__':
    assert __debug__
    print(check())
