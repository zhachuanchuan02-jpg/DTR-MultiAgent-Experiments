"""Short, credential-free, non-billing status snapshot. Does not call a model."""
from common import *
from collections import Counter
def update():
    ledger=rows(ROOT/'logs/billing.jsonl')
    now=ledger[-1]
    calls=[read(p) for p in (ROOT/'logs/calls').glob('*/*/*.json')]
    allruns=[read(p) for p in (ROOT/'logs/runs').glob('*/*.json')]
    pref=[r for r in allruns if r['arm']=='prefix'];rest=[r for r in allruns if r['arm']!='prefix']
    solved=sum(r['solved'] for r in pref)
    nfact=sum((e['lemma'] or {}).get('ok',False) for r in pref for e in r['events'])
    npriv=sum((e['lemma'] or {}).get('ok',False) and not e['shared'] for r in pref for e in r['events'])
    line=f"prefix {len(pref)} solved {solved} unsolved {len(pref)-solved} facts {nfact} private {npriv} branches {len(rest)} calls {len(calls)} cost window {now['delta']}"
    print(line)
    if not (ROOT/'GATE1_CLOSED').exists():
        s=f"""# DTR v2 进度

**Gate 1 执行中，Stage 2 未放行。** 推理仅限校准分区。Gate 1 上限 35 CNY，全项目上限 300 CNY。

| 阶段 | 已完成 | 本轮费用 | 关键结果 |
|---|---:|---:|---|
| Stage 0 | 41 个夹具 | 0.0000 CNY | 真证明 10/10 通过，负例 31/31 拒绝。Lean 4.33.1 + mathlib。近邻公开访问记录、离线调度检查已存。 |
| Stage 1 题池 | 100/100 | 0.0000 CNY | 14 题校准，86 题预留。独立声明检查通过，8 种一步策略均未解出。 |
| Stage 1 实测 | 前缀 {len(pref)}/{16 if (ROOT/"data/pressure_active.json").exists() else 14}，后缀 {len(rest)} 臂 | {now['delta']} CNY 已显示 | 前缀解决 {solved} 题，未解 {len(pref)-solved} 题。已完成前缀共 {nfact} 个机器核验的引理提交，其中 {npriv} 个私有。 |
| Stage 2 及以后 | 0 | 0.0000 CNY | 门禁关闭。预留集未发送。 |

本地已保存 {len(calls)} 次真实响应，合计 {sum(r['usage']['total_tokens'] for r in calls):,} tokens。
读数截至 {now['utc']}。以 logs/billing.jsonl 的首行 109.5799 CNY 为基准。金额晚于 token 记账，运行中累计可能有尾款尚未入账。
"""
        (ROOT/'PROGRESS.md').write_text(s)
    for r in sorted(allruns,key=lambda r:(r['id'],r['arm']))[-8:]:
        print(r['id'],r['arm'],'solved',r['solved'],'successful calls',sum(e['verified'] for e in r['events']),'facts',sum((e['lemma'] or {}).get('ok',False) for e in r['events']),'empty',sum(not e['attempted'] for e in r['events']))
if __name__=='__main__':update()
