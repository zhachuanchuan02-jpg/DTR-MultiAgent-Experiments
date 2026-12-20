"""Read-only compare all 32 measured rows, the summary tables and numerical conclusions."""
from pathlib import Path
import csv,json,re,math,statistics
R=Path(__file__).resolve().parents[1]
def data(s):return json.loads((R/'analysis'/(s+'.json')).read_bytes())
def cs(s):
    with (R/'analysis'/(s+'.csv')).open() as f:return list(csv.DictReader(f))
def tables(path):
    t=(R/path).read_text()
    return [[q.strip().replace('**','') for q in s.strip('|').split('|')] for s in t.splitlines() if s.startswith('|')]
def byname(t,k):
    rows=[r for r in t if r[0]==k]
    assert len(rows)==1,(k,len(rows))
    return rows[0][1:]
def check():
    assert __debug__
    txt=(R.parent/'GATE1_5_BRIEF.md').read_text()
    t=tables('../GATE1_5_BRIEF.md')
    a=data('account');p=data('planning');s=data('summary')
    ar=['on0','on2','on4','off0','off2','off4'];signal=data('signal')
    for k,arms in signal['outcomes'].items():
        row=byname(t,next(q[0] for q in t if q[0].startswith(k+' ') and len(q)==9))
        assert [int(v) for v in row[1:-1]]==[arms[j] for j in ar]
        assert row[-1]==str(sum(arms.values()))+'/6'
    for k,key in [('截断次数','truncated'),('未截断且有正文','noncut_body'),('成功题数','solved')]:
        row=byname(t,k)
        assert [int(y.split('/')[0]) for y in row[1:-1]]==[s['by_arm'][j][key] for j in ar]
        assert int(row[-1].split('/')[0])==s['suffix'][key]
    cases=cs('calls')
    for lab,key in [('前缀','pre'),('后缀','post'),('全部','all')]:
        w=p['fee'][key];row=byname(t,lab)
        vals=[float(y) for y in row]
        assert vals[0]==w['n']
        for v,h in zip(vals[1:5],['total','mean','median','p90']):
            assert abs(v-w[h])<=.00005001
        assert abs(vals[5]-w['mean']/12)<=.00000501
        sec=statistics.mean(float(z['latency_s']) for z in cases if key=='all' or (z['arm']=='prefix')==(key=='pre'))
        assert abs(vals[6]-sec)<.00501
    for label,k in [('按实测均价规划的项目累计','cumulative_mean'),('按 P90 单价预留的 Stage 2 增量','stage'),
         ('按 P90 单价预留的项目累计','cumulative_p90'),('距 270 元停发线','to_270'),('距 300 元硬限','to_300'),
         ('候选前缀上限 m','m'),('最多有效调用','calls')]:
        r=byname(t,label)
        assert [float(v.replace(',','')) for v in r]==[p['options'][j][k] for j in 'BC']
    for lab,k in zip(['代数与不等式','数论','组合与离散','函数与分析'],['alg','number','discrete','analysis']):
        row=byname(t,lab);assert int(row[0])==p['current_C_counts_by_domain'][k]
        for j,v in zip('BC',row[1:]):
            exp=p['options'][j]['added'][k]
            assert [int(a) for a in v.split('/')]==[exp['C'],exp['Bplus']]
    assert a['total_tokens']['tokens']==sum(int(c['tokens']) for c in cases)
    for name,num in a['total_tokens'].items():assert f'{num:,}' in txt
    for k in ('highwater_delta','highwater_including_carry','project_reserved','project_highwater','project_with_tail','total_with_tail'):
        assert f'{a[k]:.4f}' in txt
    for z in (35,270,300):assert f"{z-a['project_reserved']:.4f}" in txt
    m=tables('docs/MEASURED.md')
    every={(r['q'],r['arm']):r for r in cs('trial_metrics')}
    measured=[r for r in m if len(r)==15 and r[0] in {k[0] for k in every}]
    assert len(measured)==len(every)==32
    for row in measured:
        q,a0=row[:2];a0='prefix' if a0 in ('B+','C') else a0
        ref=every.pop((q,a0));assert row[3]==ref['vector']
        assert row[5:11]==[ref['full'],ref['private']+'/'+ref['public'],ref['body'],ref['noncut_body'],ref['entered'],ref['truncated']]
        assert int(row[11].replace(',',''))==int(ref['tokens'])
        assert abs(float(row[12].strip('†‡'))-float(ref['CNY']))<=.000051
    assert not every
    print('Verified 32 measured rows and all dose, price, budget and expansion tables')
if __name__=='__main__':check()
