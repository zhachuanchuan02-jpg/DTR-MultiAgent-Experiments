"""Write stage checkpoint only, never dispatch."""
from common import *
from decimal import Decimal as D
def status():
    if (ROOT.parent/'GATE1_5_CLOSED').exists():raise SystemExit('use terminal report after close')
    bills=rows(ROOT/'logs/billing.jsonl')
    total=max(D(x['used']) for x in bills)-D('109.5799')
    increment=max(D(x['delta']) for x in bills)
    dd=[read(f) for f in (ROOT/'logs/prefix_drafts').glob('*.json')]
    n=sum(any(e['verified'] for e in z['events']) for z in dd)
    pending=len(dd)-n
    suff=[read(f) for f in (ROOT/'logs/runs').glob('*/*.json') if f.stem!='prefix']
    nc=len(list((ROOT/'logs/calls').glob('*/*/*.json')))
    info=f"""# DTR v2 · 当前阶段 Gate 1.5

仅批准独立八题信号探针，Stage 2 禁止启动。Gate 1 的调度入口仍关闭。原进度和校验表已在[历史目录](gate15/history/)保留。

| 项目 | 当前值 |
|---|---|
| 静态筛查 | 八题两条编译路径，八种单策略，零解出。与原 100 题无重复。 |
| 完整前缀 | {len(dd)}/8，解决 {n}，未解 {pending} |
| 完整后缀 | {len(suff)} 臂，已恢复 {sum(x['solved'] for x in suff)} 臂 |
| 已记录的模型回复 | {nc} |
| 新增账面高水位 | {increment:.4f} 元，含可能延迟入账的 Gate 1 尾款。接近 18.5 元停发，硬限 20 元 |
| 全程账面高水位 | {total:.4f} 元，至本关硬限 35 元 |
| 读数时间 | {bills[-1]['utc']} |

[固定协议](gate15/PROTOCOL.md) · [题单](gate15/data/pool_manifest.csv) · [原始账单](gate15/logs/billing.jsonl)

下列记录为上一次关闸时的历史快照，旧提案已进入复审。

---

"""
    path=ROOT.parent/'PROGRESS.md'
    path.write_text(info+(ROOT/'history/PROGRESS.md').read_text())
    print(len(dd),n,pending,len(suff),nc,increment,total)
if __name__=='__main__':status()
