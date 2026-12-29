from math import comb
from common import guard, load
from ladder import RUN, ALL, digest

LABEL = dict(zip(ALL, ('老手','不传','松验证','严验证')))


def paired(x, y):
    n = x+y
    return min(1., 2*sum(comb(n,i) for i in range(min(x,y)+1))/2**n)


def report(run):
    lines = ['# 代码交接到底有没有用？','']
    if not (run/'scores.json').exists():
        return '\n'.join(lines+['24 道题还没有盲评结果。现在算不出谁做对了多少题。',''])
    f = load(run/'frozen.json')
    data = load(run/'scores.json')
    scores = data['scores']
    rows = f['rows']
    n = len(rows)
    if (not n or digest(rows) != f['sha256'] or data['sha256'] != f['sha256']
            or scores.keys() != rows.keys() or any(set(s) != set(ALL) for s in scores.values())):
        raise RuntimeError('scores do not match frozen batch')
    wins = {a:{k for k,r in scores.items() if r[a]['patch'] and r[a]['visible']
               and r[a]['regression']} for a in ALL}
    hard = set(rows)-wins['senior']
    count = sum(r['senior']['repro_verified'] for r in rows.values())
    lines += [f'共 24 题，这次评了 {n} 题。交了补丁，旧测试和隐藏测试都过，才算做对。没交也算没做对。',
              '',f'老手写出的复现测试里，有 {count}/{n} 份让原代码真的在断言处跑挂。',
              f'老手没修好 {len(hard)} 题。下面单独看新人又救回了几题。','',
              '| 谁来修 | 做对几题 | 通过率 | 老手没修好的题里又做对几题 | 过了旧测试却没过隐藏测试 |',
              '|---|---:|---:|---:|---:|']
    for a in ALL:
        k = len(wins[a])
        rescued = '—' if a == 'senior' else len(hard & wins[a])
        fake = sum(r[a]['patch'] and r[a]['visible'] and not r[a]['regression'] for r in scores.values())
        lines.append(f'| {LABEL[a]} | {k}/{n} | {k/n:.1%} | {rescued} | {fake} |')
    lines += ['', '## 同一道题，谁单独做对了？','',
              '两边都对或都错的题先放一边。假如两边胜算一样，出现这么大或更大差距的概率就是精确双侧 p 值。没有独胜时记为 1。','']
    for a,b in [('C_strict','C_none'),('C_strict','C_loose'),('C_loose','C_none')]:
        x,y = len(wins[a]-wins[b]),len(wins[b]-wins[a])
        lines.append(f'- {LABEL[a]} 对 {LABEL[b]}，{LABEL[a]}独赢 {x} 题，{LABEL[b]}独赢 {y} 题，p = {paired(x,y):.10g}。')
    return '\n'.join(lines)+'\n'


def main(run=RUN):
    text = report(run)
    guard(len(text.encode())+8192)
    run.mkdir(exist_ok=True)
    (run/'report_ladder.md').write_text(text)
    print(text)


if __name__ == '__main__':
    main()
