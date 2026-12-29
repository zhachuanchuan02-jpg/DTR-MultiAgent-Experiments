"""Plain-language results, without model judging."""
import argparse
from pathlib import Path

from dr_common import MODES, atomic, run_dir
from eval_dr import ROLES, evaluate

NAMES = dict(senior='老手', DR_keep='保留全部对话', DR_none='从头开始',
             DR_evidence_only='只看原文', DR_guess_only='只看猜想', DR_both='原文加猜想')
GATES = ('GATE1_100PCT_SUBMIT', 'GATE2_DISAGREE_GE4_AND_RESCUE_GE2')
GATE_LABELS = ('第一关：有效交卷率达到百分之百', '第二关：至少四题有分歧且至少救回两题')


def rate(n, d):
    return '%d/%d（%.1f%%）' % (n, d, n*100/d) if d else '无可比题'


def mean(n, d):
    return '%.3f' % (n/d) if d else '无可比题'


def render(stats, backend, mode):
    s = stats
    lines = ['# 深度研究交接实验' + ('冒烟检查' if mode == 'smoke' else '正式结果'), '']
    if backend == 'mock':
        lines += ['本次使用模拟回复，只检查程序能否跑通，成绩不能用来判断交接效果。', '']
    lines += [
        '共 %d 题，有效交卷 %s。传输失败 %d 次，空猜想 %d 份，违规笔记重写 %d 次。' %
        (s['n'], rate(s['submitted'], s['total']), s['failed'], s['empty'], s['rewrites']),
        '传输失败和未运行的记录不计分。其他未交答案按零分算。老手已交答案单独保留，笔记不合格时不算有效交卷。',
        '', '## 各组答得怎样', '',
        '|组别|有效交卷|传输失败|未运行|计分题数|完全答对|平均词语匹配分|',
        '|---|---|---|---|---|---|---|']
    for arm in ROLES:
        c = s['counts'][arm]
        lines.append('|%s|%s|%d|%d|%d|%s|%s|' % (
            NAMES[arm], rate(c['submitted'], s['n']), c['transport_failed'],
            c['missing'], c['n'], rate(c['em'], c['n']), mean(c['f1'], c['n'])))
    lines += ['', '答案按统一格式和别名核对。词语匹配分同时考虑多写和漏写，满分为一分。',
              '', '## 老手的答案怎样影响下一组', '',
              '五组都能计分且正误有分歧的有 %d 题。老手猜错后至少有一组纠正的有 %d 题，每题只算一次。' %
              (s['disagree'], s['rescued']),
              '下面两项比例只看老手交了错误答案且该组能计分的题。照搬按统一格式后的答案是否相同来算。',
              '', '|组别|救回题数|把对的改错|照搬错误答案率|纠错率|', '|---|---|---|---|---|']
    for arm in ('DR_evidence_only', 'DR_both', 'DR_guess_only', 'DR_none', 'DR_keep'):
        c = s['counts'][arm]
        lines.append('|%s|%d|%d|%s|%s|' % (NAMES[arm], c['rescued'], c['spoiled'],
                                         rate(c['copied'], c['wrong']),
                                         rate(c['rescued'], c['wrong'])))
    lines += ['', '## 逐题比较', '',
              '只比较两组都有成绩的题。假设两组机会相同，最后一列给出只在一边答对的题数之差达到当前大小或更大的双侧精确概率。',
              '', '|左组|右组|可比题数|仅左组对|仅右组对|双侧概率|', '|---|---|---|---|---|---|']
    for pair in s['pairs']:
        lines.append('|%s|%s|%d|%d|%d|%s|' % (
            NAMES[pair['left']], NAMES[pair['right']], pair['n'], pair['better'],
            pair['worse'], '%.6g' % pair['p'] if pair['p'] is not None else '无可比题'))
    if mode == 'smoke':
        lines += ['', '## 能否进入正式实验', '',
                  '第一关要求老手和五组全部有效交卷，没有超时计零和空猜想。',
                  '第二关要求十题里至少四题五组正误有分歧，至少两题老手猜错后有组纠正。', '']
        for label, passed in zip(GATE_LABELS, (s['gate1'], s['gate2'])):
            lines.append('- %s（%s）' % (label, '通过' if passed else '未通过'))
        lines += ['', '两关都通过才可放行。模拟检查不作为正式放行依据。']
    return '\n'.join(lines) + '\n'


def report(backend, mode, directory):
    stats = evaluate(backend, mode, directory)
    content = render(stats, backend, mode)
    path = directory / ('report_%s_%s.md' % (backend, mode))
    atomic(path, content)
    if mode == 'smoke':
        for name, passed in zip(GATES, (stats['gate1'], stats['gate2'])):
            print(name, 'PASS' if passed else 'FAIL')
    print(path)
    return stats


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--backend', choices=('mock', 'ds', 'gpt'), required=True)
    parser.add_argument('--mode', choices=MODES, default='smoke')
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    report(args.backend, args.mode, args.out or run_dir(args.backend))
