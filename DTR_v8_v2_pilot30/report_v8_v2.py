"""Offline report. Restrict paired comparisons to completed problem IDs."""
from collections import Counter
import pilot_v8_v2 as p
from core import write, read, require, sha


def report(out=p.OUT):
    entries = list(p.cohort())
    baseline = read(p.ROOT/'baseline_v7_pilot30.json')
    stats = Counter()
    completed = {}
    for q,snap,_ in entries:
        pid = q['id']
        parent = sha(snap)
        tokens = 0
        events = []
        for r in range(3,6):
            path = out/pid/p.ARM/f'r{r}.json'
            if not path.exists():
                break
            row = p.t6.check_sha(read(path), str(path))
            items = row['items']
            require(parent == row['parent'] and [x[0]['seat'] for x in items]==[1,2,3,4], 'round drift')
            parent = sha(items)
            tokens += row['tokens']
            events.extend(e for e,_,_ in items)
            won = any(e['verified'] for e,_,_ in items)
            if won or r == 5:
                completed[pid] = (won,tokens)
                for e in events:
                    stats[e['filter']] += 1
                    stats['dispatch'] += bool(e['dispatch'])
                    stats['fill'] += bool(e['fill'])
                    stats['extra'] += e['fill'] not in (None,'exact','by_exact')
                    stats['direct'] += bool(e['constants'])
                    stats['strict'] += e['strict']
                    stats['loose'] += e['loose']
                break
    n = len(completed)
    lines = [f'# {p.ARM} · Mathlib 长证明小试', '',
             f'已完成 {n}/30 题。仅统计首胜轮或第 5 轮已封存的题目。', '',
             '各组均从 r3 起累计至本组首胜轮末，未胜计至 r5。共用的 r1–r2 不计。', '',
             '|对手|配对题数|对手胜题|对手按首胜轮对齐 tokens|v8 胜题|v8 tokens|',
             '|---|---:|---:|---:|---:|---:|']
    for arm,base in baseline.items():
        rows = [base['records'][pid] for pid in completed]
        values = [n,sum(x['win'] for x in rows),sum(x['early_tokens'] for x in rows),
                  sum(x[0] for x in completed.values()),sum(x[1] for x in completed.values())]
        lines.append('|'+arm+'|'+'|'.join(str(x) if n or i==0 else '—' for i,x in enumerate(values))+'|')
    if not n:
        lines.extend(['','尚无 v8 完整结果，不能据此判断胜率或成本。'])
    lines += ['', '## 骨架与 FACT', '',
              '|过滤的退化骨架数|first 回退|零进展|有效派单|补洞 FACT 命中|其中需扩展策略|语义直接依赖|续写严格|续写宽松|',
              '|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    counts = [stats['fallback']+stats['zero']] + [stats[k] for k in
              ('fallback','zero','dispatch','fill','extra','direct','strict','loose')]
    lines += ['|'+'|'.join(str(x) if n else '—' for x in counts)+'|', '',
              '按席次计。有效派单指实际附入请求的骨架。补洞要求回填通过且证明项直接引用新 FACT。'
              '带参数补洞 FACT 计入总命中。扩展策略指裸 exact 失败后用 apply、占位符、simpa 等成功，不能单凭策略判定参数个数。语义直接依赖统计成功证明中直接引用 FACT 的席次。续写只看接单席的成功证明，严格要求按序保留洞外片段，宽松另接受至少两个相同的局部命题。', '',
              r'公平边界沿用 v7 原 BANNED 正则，含 `eval\w*`，可能同时拦截合法的 eval 系列标识符。探测用 sorry 不计为证明。']
    write(out/'report_v8_v2.md','\n'.join(lines)+'\n')
    print(out/'report_v8_v2.md', f'{n}/30')


if __name__ == '__main__':
    report()
