"""Render a plain-language report from scored records."""
import argparse

from dr_common import ARMS, MODES, atomic, frozen, load, run_dir

LABEL = dict(DR_keep='接着老手的对话查', DR_none='从头查',
             DR_evidence_only='只看老手读过的原文', DR_guess_only='只看老手的猜测和方向',
             DR_both='原文和猜测都看')
GATES = ('GATE1_SENIOR_EM_1_TO_3', 'GATE2_ALL_COMPLIANT')


def gates(s):
    full = s['n'] == 5
    first = full and not s['senior']['missing'] and 1 <= s['senior']['correct'] <= 3
    second = (full and not s['zero_evidence'] and not s['verification_failures']
              and s['senior']['compliant'] == 5
              and all(s['arms'][a]['compliant'] == 5 for a in ARMS))
    return first, second


def percent(value):
    return '不适用' if value is None else '%.1f%%' % (100 * value)


def render(s):
    smoke = s['mode'] == 'smoke'
    name = {'mock': '离线模拟', 'gpt': '本地客户端', 'ds': '远程接口'}[s['backend']]
    lines = ['# %s查题结果（%s）' % ('小规模试跑' if smoke else '正式', name), '',
             '本次安排了 %d 道题。老手先查一遍，再用五种办法分别查一遍。' % s['n'], '']
    if s['backend'] == 'mock':
        lines += ['这次只检查程序能否跑通，分数不能用来判断模型的能力。', '']
    missing = sum(group['missing'] for group in [s['senior'], *s['arms'].values()])
    hits = sum(group['soft_limit_hits'] for group in [s['senior'], *s['arms'].values()])
    if missing:
        lines += ['还有 %d 份记录缺失，暂按未交算。两组比较时只看双方都有记录的题。' % missing, '']
    if smoke:
        first, second = gates(s)
        lines += ['## 能不能开始正式跑', '',
                  '要跑满五题，下面两项都通过才放行。', '',
                  '- 老手答对一到三题才通过。这次答对 %d 题，%s。' %
                  (s['senior']['correct'], '通过' if first else '未通过'),
                  '- 老手和五组都要按规则查完并交卷，每题都要有核对无误的原文。这次%s。' %
                  ('通过' if second else '未通过'), '']
    lines += ['## 老手查得怎么样', '',
              '答案去掉英文冠词和标点，忽略大小写和多余空格后，和标准答案或任一别名一样就算答对。'
              '用词得分看双方有多少词相同，少写和多写都会扣分。没交卷或超过预算都得零分。', '',
              '| 需要查几步 | 题数 | 答对 | 答对比例 | 平均用词得分 | 未交 |',
              '|---|---:|---:|---:|---:|---:|']
    for label, g in [('三步', s['senior_by_hop']['3']), ('四步', s['senior_by_hop']['4']),
                     ('合计', s['senior'])]:
        lines.append('| %s | %d | %d | %s | %s | %d |' %
                     (label, g['n'], g['correct'], percent(g['em']), percent(g['f1']),
                      g['unsubmitted']))
    senior = s['senior']
    lines += ['', '老手读到了全部所需段落的 %s。交接的 %d 段原文中，%d 段和原文完全一致。'
              '有 %d 题没读到任何原文，有 %d 题的原文核对没通过。' %
              (percent(senior['support_recall']), senior['evidence_total'],
               senior['evidence_valid'], s['zero_evidence'], s['verification_failures']), '',
              '## 换个办法查，结果怎样', '',
              '改对和改错都以老手的答案为准。每阶段最多搜六次、读六次，十六轮内交卷一次。'
              '接着老手查的组要再追搜一次，读一篇新文或重读核查一次。其他组和老手都要追搜两次，'
              '读至少两篇不同的文章，其中至少一篇要在追搜后首次读到。', '',
              '搜索或阅读次数用完后再试，只提醒，不执行，仍占一轮。这次共提醒了 %d 次。'
              '收到提醒后，只要没有其他违规，并在时间和用量限制内按要求交卷，仍算按规则完成。' % hits, '',
              '| 查法 | 答对 | 答对比例 | 平均用词得分 | 未交 | 改对 | 改错 | 按规则完成 |',
              '|---|---:|---:|---:|---:|---:|---:|---:|']
    for arm in ARMS:
        g = s['arms'][arm]
        lines.append('| %s | %d | %s | %s | %d | %d | %d | %s |' %
                     (LABEL[arm], g['correct'], percent(g['em']), percent(g['f1']),
                      g['unsubmitted'], g['rescued'], g['harmed'], percent(g['compliance_rate'])))
    lines += ['', '## 找到了多少重要段落', '',
              '把每道题需要的段落加起来，看看读到了其中多少。同一道题里反复读一段只算一次。', '',
              '| 查法 | 收到的原文核对通过比例 | 自己读到的比例 | 算上老手交来的原文 |',
              '|---|---:|---:|---:|']
    for arm in ARMS:
        g = s['arms'][arm]
        lines.append('| %s | %s | %s | %s |' % (LABEL[arm], percent(g['evidence_pass_rate']),
                     percent(g['support_recall']), percent(g['combined_support_recall'])))
    lines += ['', '## 两种查法放在一起比', '',
              '先看只给原文和从头查有多大区别，后面三项作为补充。只看一边答对的题。'
              '假如两种查法赢的机会相同，最后一列表示任一方领先这么多或更多的概率。', '',
              '| 左边 | 右边 | 一起查过的题数 | 只有左边对 | 只有右边对 | 出现这么大或更大差距的概率 |',
              '|---|---|---:|---:|---:|---:|']
    for c in s['comparisons']:
        p = '不适用'
        if c['p_value'] is not None:
            p = ('%.10f' % (100 * c['p_value'])).rstrip('0').rstrip('.') + '%'
        lines.append('| %s | %s | %d | %d | %d | %s |' %
                     (LABEL[c['left']], LABEL[c['right']], c['paired'], c['wins'], c['losses'], p))
    return '\n'.join(lines) + '\n'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--backend', choices=('mock', 'gpt', 'ds'), required=True)
    parser.add_argument('--mode', choices=MODES, required=True)
    args = parser.parse_args()
    root = run_dir(args.backend)
    scores = load(root / ('scores_' + args.mode + '.json'))
    if (scores['backend'], scores['mode'], scores['freeze']) != (
            args.backend, args.mode, frozen(args.mode)[1]):
        raise SystemExit('评分记录与当前题池不符')
    path = root / ('report_%s_%s.md' % (args.backend, args.mode))
    atomic(path, render(scores))
    print(path.name)
    if args.mode == 'smoke':
        for label, passed in zip(GATES, gates(scores)):
            print(label, 'PASS' if passed else 'FAIL')


if __name__ == '__main__':
    main()
