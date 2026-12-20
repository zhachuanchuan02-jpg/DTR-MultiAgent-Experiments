"""Two independent finite-sample analyses of the six paired Stage 3 outcomes.

One subject per row. Percentile intervals are descriptive: they enumerate the
complete empirical *paired-question* bootstrap distribution, not its Monte
Carlo approximation. Only the three frozen contrasts enter the Holm family.
"""
import json
import math
import hashlib
from collections import Counter
from fractions import Fraction

NAMES = ("Keep", "Reset4", "Random2", "Whom", "When", "Control")
PRIMARY = ("Whom", "When", "Control")


def _check(rows):
    if len(rows) > 80 or len({r["p"] for r in rows}) != len(rows):
        raise ValueError("expected at most 80 distinct question identifiers")
    for r in rows:
        if not r["p"] or any(type(r[a]) not in (int, bool) or r[a] not in (0, 1)
                             for a in NAMES):
            raise ValueError("one complete binary six-arm row per eligible subject")


def _convolve(d):
    """Route A: discrete convolution of empirical masses {-1, 0, +1}."""
    n = len(d)
    counts = Counter(d)
    distribution = {0: 1}
    for _ in range(n):
        nxt = Counter()
        for x, mass in distribution.items():
            for step, count in counts.items():
                nxt[x + step] += mass * count
        distribution = nxt
    denom = n ** n
    cdf = 0
    interval = []
    for offset, mass in sorted(distribution.items()):
        cdf += mass
        while len(interval) < 2 and 40 * cdf >= (1, 39)[len(interval)] * denom:
            interval.append(offset)
    if cdf != denom or len(interval) != 2:
        raise ArithmeticError("paired convolution")
    return tuple(interval)


def _enumerate(plus, minus, same):
    """Route B: enumerate numbers of wins, losses and ties with multiplicities."""
    n = plus + minus + same
    mass = [0] * (2 * n + 1)
    for i in range(n + 1):
        for j in range(n + 1 - i):
            count = math.comb(n, i) * math.comb(n - i, j)
            mass[i - j + n] += count * plus ** i * minus ** j * same ** (n - i - j)
    if sum(mass) != n ** n:
        raise ArithmeticError("paired multinomial")
    result = []
    for numerator in (1, 39):
        order = (sum(mass) * numerator + 39) // 40
        for idx, val in enumerate(mass):
            order -= val
            if order <= 0:
                result.append(idx - n)
                break
    return tuple(result)


def _path_a(rows):
    wins = {a: sum(r[a] for r in rows) for a in NAMES}
    tests = {}
    for a in PRIMARY:
        d = [r[a] - r["Random2"] for r in rows]
        w, l = d.count(1), d.count(-1)
        m = w + l
        p = Fraction(sum(math.comb(m, j) for j in range(w, m + 1)), 1 << m)
        tests[a] = (w, l, len(rows) - m, _convolve(d), p)
    previous = Fraction(0)
    for i, a in enumerate(sorted(tests, key=lambda k: tests[k][4])):
        previous = max(previous, min(Fraction(1), (3 - i) * tests[a][4]))
        tests[a] += (previous,)
    return wins, tests


def _path_b(rows):
    columns = {key: {r["p"] for r in rows if r[key]} for key in NAMES}
    baseline = columns["Random2"]
    tests = {}
    for key in ("Control", "When", "Whom"):
        winners = columns[key]
        gained, lost = len(winners - baseline), len(baseline - winners)
        same = len(rows) - len(winners ^ baseline)
        m = gained + lost
        # Complementary lower tail, via Pascal recursion rather than comb().
        dist = [1]
        for _ in range(m):
            dist = [x + y for x, y in zip([0] + dist, dist + [0])]
        p = 1 - Fraction(sum(dist[:gained]), sum(dist))
        tests[key] = (gained, lost, same, _enumerate(gained, lost, same), p)
    # Holm at a given p is the largest preceding product, ties included.
    probs = [v[4] for v in tests.values()]
    for key, val in tests.items():
        adjusted = max(p * sum(q >= p for q in probs) for p in probs if p <= val[4])
        tests[key] += (min(Fraction(1), adjusted),)
    return {key: len(ids) for key, ids in columns.items()}, tests


def _digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":"),
                                     default=str).encode()).hexdigest()


def compare(rows):
    """Fail closed on incomplete records, repeated subjects or path disagreements."""
    rows = list(rows)
    _check(rows)
    n = len(rows)
    first, second = _path_a(rows), _path_b(rows)
    if first != second:
        raise ArithmeticError("two paired analyses disagree")
    wins, tests = first
    result = {
        "n": n, "status": "PASS" if n else "NO_ELIGIBLE", "differences": 0,
        "path_a_sha256": _digest(first), "path_b_sha256": _digest(second),
        "wins": wins, "rates": {a: wins[a] / n if n else None for a in NAMES},
        "reference": "Random2", "contrasts": {},
        "family": list(PRIMARY), "alpha": 0.05, "alternative": "greater",
        "method": "exact paired McNemar right tail, Holm correction across 3",
        "interval": "95% empirical paired-question bootstrap percentile, exact finite distribution; pointwise",
    }
    if n:
        for a, (up, down, tied, bounds, p, holm) in tests.items():
            result["contrasts"][a] = {
                "up": up, "down": down, "tied": tied, "delta": (up - down) / n,
                "ci95": [k / n for k in bounds],
                "p": float(p), "holm": float(holm),
                "p_fraction": str(p), "holm_fraction": str(holm),
                "reject": holm <= Fraction(1, 20),
            }
    return result
