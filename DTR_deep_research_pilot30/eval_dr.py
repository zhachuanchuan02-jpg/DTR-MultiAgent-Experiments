"""Deterministic scoring and paired exact tests. Reference data stays here."""
import argparse
from collections import Counter
import fcntl
from math import comb

from bm25 import BM25
from dr_common import (ARMS, MODES, ROOT, atomic, frozen, identity, load, normalize,
                       run_dir, sealed, valid)
from env_dr import violations, within_limits
from handoff import extract

PAIRS = (('DR_evidence_only', 'DR_none'), ('DR_both', 'DR_evidence_only'),
         ('DR_guess_only', 'DR_none'), ('DR_keep', 'DR_none'))


def score(answer, reference):
    pred = normalize(answer)
    if not pred:
        return 0, 0.0
    tokens = Counter(pred.split())
    em, f1 = 0, 0.0
    for value in [reference['answer'], *reference['answer_aliases']]:
        target = normalize(value)
        words = Counter(target.split())
        overlap = sum((tokens & words).values())
        em = max(em, int(pred == target))
        f1 = max(f1, 2 * overlap / (sum(tokens.values()) + sum(words.values())))
    return em, f1


def exact_p(wins, losses):
    n = wins + losses
    return min(1.0, 2 * sum(comb(n, i) for i in range(min(wins, losses) + 1)) / 2**n)


def references(mode):
    rows, freeze = frozen(mode, scoring=True)
    refs = load(ROOT / 'gold' / ('gold_' + MODES[mode] + '.json'))
    if [(r['qid'], r['hop']) for r in rows] != [(r['qid'], r['hop']) for r in refs]:
        raise ValueError('题目与答案不对应')
    return rows, freeze, {r['qid']: r for r in refs}


def measure(record, ref, inherited=()):
    support = set(ref['support_doc_ids'])
    reads = set(record['reads']) if record else set()
    submitted = compliant = False
    em, f1 = 0, 0.0
    if record:
        within = within_limits(record)
        submitted = record['status'] == 'submitted' and record['counts']['submit'] == 1
        compliant = (submitted and within and record['compliant']
                     and not violations(record['turns']))
        if submitted and within:
            em, f1 = score(record['answer'], ref)
    return dict(em=em, f1=f1, submitted=submitted, compliant=compliant,
                soft_limit_hits=record['soft_limit_hits'] if record else 0,
                status=record['status'] if record else 'missing',
                support_hits=len(reads & support), support_total=len(support),
                combined_hits=len((reads | set(inherited)) & support))


def ratio(num, den):
    return num / den if den else None


def summarize(details, name):
    group = [r[name] for r in details]
    n = len(group)
    correct = sum(x['em'] for x in group)
    compliant = sum(x['compliant'] for x in group)
    total = sum(x['support_total'] for x in group)
    hits = sum(x['support_hits'] for x in group)
    seen = sum(x['combined_hits'] for x in group)
    stats = dict(n=n, correct=correct, em=ratio(correct, n),
                 f1=ratio(sum(x['f1'] for x in group), n),
                 unsubmitted=sum(not x['submitted'] for x in group),
                 missing=sum(x['status'] == 'missing' for x in group),
                 soft_limit_hits=sum(x['soft_limit_hits'] for x in group),
                 compliant=compliant, compliance_rate=ratio(compliant, n),
                 support_hits=hits, support_total=total, support_recall=ratio(hits, total),
                 combined_support_recall=ratio(seen, total))
    if name != 'senior':
        stats['rescued'] = sum(r[name]['em'] > r['senior']['em'] for r in details)
        stats['harmed'] = sum(r[name]['em'] < r['senior']['em'] for r in details)
    if name in ('senior', 'DR_keep', 'DR_evidence_only', 'DR_both'):
        checked = sum(r['verification']['total'] for r in details)
        passed = sum(r['verification']['valid'] for r in details)
        stats.update(evidence_valid=passed, evidence_total=checked,
                     evidence_pass_rate=ratio(passed, checked))
    else:
        stats.update(evidence_valid=0, evidence_total=0, evidence_pass_rate=None)
    return stats


def compare(details, a, b):
    pairs = [(r[a]['em'], r[b]['em']) for r in details
             if 'missing' not in (r[a]['status'], r[b]['status'])]
    wins = pairs.count((1, 0))
    losses = pairs.count((0, 1))
    return dict(left=a, right=b, paired=len(pairs), wins=wins, losses=losses,
                p_value=exact_p(wins, losses) if pairs else None)


def evaluate(backend, mode):
    rows, freeze, refs = references(mode)
    root = run_dir(backend)
    base = root / mode
    plan = load(base / 'plan.json')
    rows = rows[:len(plan['qids'])]
    if not rows or plan != dict(freeze=freeze, qids=[r['qid'] for r in rows]):
        raise ValueError('运行清单与冻结题池不一致')
    index = BM25(load(ROOT / 'pool/corpus.json'))
    details = []
    for row in rows:
        qid = row['qid']
        directory = base / qid

        def read(arm, parent):
            path = directory / (arm + '.json')
            if not path.exists():
                return None
            obj = load(path)
            if not valid(obj, identity(freeze, backend, mode, row, arm, parent)):
                raise ValueError('运行记录校验失败，请续跑修复 ' + qid + ' ' + arm)
            return obj

        senior = read('senior', None)
        transfer = extract(senior or dict(turns=[]), index.docs)
        stop = None
        if transfer['zero_evidence']:
            stop = 'ZERO_EVIDENCE_STOP'
        elif not transfer['verification']['ok']:
            stop = 'EVIDENCE_VERIFICATION_STOP'
        handoff = directory / 'handoff.json'
        ready = senior and handoff.exists()
        if ready and load(handoff) != sealed(dict(transfer, parent=senior['sha256'], stop=stop)):
            raise ValueError('交接记录校验失败，请续跑修复 ' + qid)
        detail = dict(qid=qid, hop=row['hop'], senior=measure(senior, refs[qid]),
                      verification=transfer['verification'],
                      zero_evidence=bool(senior and transfer['zero_evidence']))
        for arm in ARMS:
            record = read(arm, senior['sha256']) if ready and not stop else None
            inherited = senior['reads'] if record and arm in (
                'DR_keep', 'DR_evidence_only', 'DR_both') else ()
            detail[arm] = measure(record, refs[qid], inherited)
        details.append(detail)
    by_hop = {str(h): summarize([r for r in details if r['hop'] == h], 'senior')
              for h in (3, 4)}
    result = dict(backend=backend, mode=mode, freeze=freeze, n=len(rows),
                  senior=summarize(details, 'senior'), senior_by_hop=by_hop,
                  arms={arm: summarize(details, arm) for arm in ARMS},
                  zero_evidence=sum(r['zero_evidence'] for r in details),
                  verification_failures=sum(not r['verification']['ok'] for r in details),
                  comparisons=[compare(details, a, b) for a, b in PAIRS], details=details)
    path = root / ('scores_' + mode + '.json')
    atomic(path, result)
    print(path.name)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--backend', choices=('mock', 'gpt', 'ds'), required=True)
    parser.add_argument('--mode', choices=MODES, required=True)
    args = parser.parse_args()
    with (run_dir(args.backend) / '.lock').open('r') as lock:
        fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        evaluate(args.backend, args.mode)


if __name__ == '__main__':
    main()
