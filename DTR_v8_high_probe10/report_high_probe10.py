"""Offline, matched by problem ID and stopped at each arm's first winning round."""
from itertools import combinations
from math import comb
from run_high_probe10 import T6, T8, cohort, p, read, require, sha, t6
from core import write

LOW = ('T0_blank_on', 'T6_keep1_fact_only')
ARMS = (*LOW, T6, T8)


def high(folder, snap):
    parent, tokens, events = sha(snap), 0, []
    for r in range(3, 6):
        path = folder/f'r{r}.json'
        if not path.exists():
            return None
        row = t6.check_sha(read(path), str(path))
        items = row['items']
        require(row['parent'] == parent and [x[0]['seat'] for x in items] == [1,2,3,4],
                'round drift')
        parent = sha(items)
        tokens += row['tokens']
        events.extend(e for e, _, _ in items)
        if any(e['verified'] for e, _, _ in items) or r == 5:
            won = any(e['verified'] for e, _, _ in items)
            return dict(win=won, first=r if won else None, early_tokens=tokens, events=events)


def exact(a, b):
    n = a+b
    return min(1, 2*sum(comb(n, i) for i in range(min(a,b)+1))/2**n)


def cell(x):
    if x is None:
        return '待跑或未完'
    return (f"胜 r{x['first']}" if x['win'] else '未胜') + f" / {x['early_tokens']:,}"


def table(lines, *cols):
    lines.append('|' + '|'.join(map(str, cols)) + '|')


def report(out=p.OUT):
    base = read(p.ROOT/'baseline_v7_pilot30.json')
    rows = []
    lines = ['# 10 题配对探针', '',
             '前两组是归档 low，后两组是 high。每格为结果 / tokens。从 r3 算到本组首胜轮末，未胜算到 r5。共用前缀不计。', '']
    table(lines, '题号', *ARMS, '退化过滤', '有效派单', '补洞 FACT 命中', '语义直接依赖', '严格续写', '宽松续写')
    table(lines, *(['---']*11))
    for q, snap, _ in cohort():
        pid = q['id']
        row = {a: base[a]['records'][pid] for a in LOW}
        row.update({a: high(out/pid/a, snap) for a in (T6,T8)})
        rows.append(row)
        counts = ['—']*6
        if row[T8]:
            events = row[T8]['events']
            counts = [sum(e['filter'] in ('fallback','zero') for e in events)]
            counts += [sum(bool(e[k]) for e in events)
                       for k in ('dispatch','fill','constants','strict','loose')]
        table(lines, pid, *(cell(row[a]) for a in ARMS), *counts)
    lines += ['', '末六列只计 T8 high 的席次。退化过滤合计 first 回退和零进展。有效派单指骨架实际进入提示词。'
              '补洞要求回填通过且直接引用新 FACT，含带参数回填。语义直接依赖指完整证明直接引用 FACT。'
              '严格续写要求按序保留洞外片段，宽松续写还接受至少两个相同局部命题。', '',
              '## 配对胜负', '', '只比较双方都已完成的题。两列 tokens 为这些题各自的总用量。', '']
    table(lines, '甲','乙','配对题数','仅甲胜','仅乙胜','都胜','都未胜','精确双侧 McNemar p','甲 tokens','乙 tokens')
    table(lines, *(['---']*10))
    for a,b in combinations(ARMS,2):
        pairs = [(x[a],x[b]) for x in rows if x[a] and x[b]]
        if not pairs:
            table(lines,a,b,0,*(['—']*7))
            continue
        wins = [(x['win'],y['win']) for x,y in pairs]
        left,right,both,neither = [wins.count(k) for k in [(1,0),(0,1),(1,1),(0,0)]]
        totals = [sum(pair[i]['early_tokens'] for pair in pairs) for i in (0,1)]
        table(lines,a,b,len(pairs),left,right,both,neither,exact(left,right),*totals)
    lines += ['', r'沿用 v7 原 BANNED 正则，含 `eval\w*`，可能误拦合法标识符。含 sorry 的骨架不算胜。']
    path = out/'report_high_probe10.md'
    write(path, '\n'.join(lines)+'\n')
    print(path)


if __name__ == '__main__':
    report()
