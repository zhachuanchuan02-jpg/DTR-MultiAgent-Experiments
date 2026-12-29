"""Deterministic answer comparison and paired analyses."""
import math
import re
import unicodedata
from collections import Counter

from dr_common import ARMS, MODES, ROOT, frozen, load, valid, identity, failed_record

CLOCK = re.compile(r'(?<![\w:])(0?[1-9]|1[0-2])(?::([0-5]\d))?\s*([ap])\.?\s*m\b\.?')
NUMBER = re.compile(r'(?<![\w.,])([+-]?\d{1,3}(?:,\d{3})+)(?!\d|,\d)')
TOKEN = re.compile(r'(?<!\w)[+-]?(?:\d+:\d{2}|\d*\.\d+|\d+)|[^\W_]+|[%°]', re.UNICODE)


def normalize(s):
    s = unicodedata.normalize('NFKC', s).lower().replace('−', '-')
    s = CLOCK.sub(lambda m: '%02d:%s' % (int(m[1]) % 12 + 12 * (m[3] == 'p'),
                                         m[2] or '00'), s)
    s = NUMBER.sub(lambda m: m[1].replace(',', ''), s)
    s = re.sub(r'(?<=\w)[’\x27](?=\w)', '', s)
    return ' '.join(w for w in TOKEN.findall(s) if w not in ('a', 'an', 'the'))


def score(answer, gold):
    pred = normalize(answer)
    p = Counter(pred.split())
    em = f1 = 0
    for ref in [gold['answer']] + gold['answer_aliases']:
        target = normalize(ref)
        if not target or not pred:
            continue
        g = Counter(target.split())
        em = max(em, int(pred == target))
        f1 = max(f1, 2 * sum((g & p).values()) / (sum(g.values()) + sum(p.values())))
    return em, f1


PAIRS = (('DR_evidence_only', 'DR_none'), ('DR_both', 'DR_evidence_only'),
         ('DR_guess_only', 'DR_none'), ('DR_keep', 'DR_none'))
ROLES = ('senior', *ARMS)


def exact(a, b):
    """Two-sided conditional test, given the number of discordant pairs."""
    n = a + b
    return min(1.0, 2 * sum(math.comb(n, k) for k in range(min(a, b)+1)) / (2 ** n))


def evaluate(backend, mode, directory):
    from handoff import guess_from, evidence_from
    pool, freeze = frozen(mode, scoring=True)
    gold = {g['qid']: g for g in load(ROOT / 'gold' / ('gold_' + MODES[mode] + '.json'))}
    rows, empty, rewrites = [], 0, 0
    counts = {arm: Counter() for arm in ROLES}
    for q in pool:
        qid = q['qid']
        row, parent = {}, None
        for arm in ROLES:
            c = counts[arm]
            path = directory / mode / qid / (arm + '.json')
            if not path.exists() or (arm != 'senior' and parent is None):
                c['missing'] += 1
                continue
            record = load(path)
            key = identity(freeze, backend, mode, qid, arm, parent)
            if not valid(record, key):
                if failed_record(record, key):
                    c['transport_failed'] += 1
                    rewrites += record['rewrites']
                    continue
                raise ValueError('记录与冻结题库或交接版本不符')
            answer = record['answer']
            if arm == 'senior':
                parent = record['sha256']
                evidence_from(record['current'], q['docs'])
                empty += int(not guess_from(record, q['docs']))
                rewrites += record['rewrites']
            submitted = record['status'] == 'submitted' and bool(answer.strip())
            em, f1 = score(answer, gold[qid])
            row[arm] = dict(em=em, f1=f1, answer=normalize(answer))
            c.update(dict(n=1, submitted=int(submitted), em=em, f1=f1))
        rows.append(row)
    return summarize(rows, counts, empty, rewrites)


def summarize(rows, counts, empty, rewrites):
    disagree = rescued = 0
    for row in rows:
        if all(arm in row for arm in ARMS):
            disagree += int(len({row[arm]['em'] for arm in ARMS}) > 1)
        senior = row.get('senior')
        if not senior or not senior['answer']:
            continue
        wrong = not senior['em']
        if wrong and any(row[a]['em'] for a in ARMS if a in row):
            rescued += 1
        for arm in ARMS:
            if arm not in row:
                continue
            outcome = row[arm]
            c = counts[arm]
            if wrong:
                c['wrong'] += 1
                c['copied'] += int(outcome['answer'] == senior['answer'])
                c['rescued'] += outcome['em']
            else:
                c['spoiled'] += 1 - outcome['em']
    pairs = []
    for left, right in PAIRS:
        values = [(row[left]['em'], row[right]['em']) for row in rows
                  if left in row and right in row]
        better, worse = values.count((1, 0)), values.count((0, 1))
        pairs.append(dict(left=left, right=right, n=len(values), better=better,
                          worse=worse, p=exact(better, worse) if values else None))
    submitted = sum(c['submitted'] for c in counts.values())
    total = len(rows) * len(ROLES)
    failed = sum(c['transport_failed'] for c in counts.values())
    return dict(n=len(rows), counts=counts, submitted=submitted, total=total, failed=failed,
                empty=empty, rewrites=rewrites, disagree=disagree, rescued=rescued, pairs=pairs,
                gate1=(submitted == total and failed == empty == 0),
                gate2=(disagree >= 4 and rescued >= 2))
