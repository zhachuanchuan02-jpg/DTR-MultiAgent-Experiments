"""Money audit from immutable records only, independent of the live machinery.

All admission arithmetic is rational; the receipt allocator uses integer units
of 1e-10 CNY and never rounds individual marginal cost estimates.
"""
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
import json

USAGE = ("input_tokens", "cache_read_tokens", "output_tokens",
         "reasoning_tokens", "total_tokens")
NCOUNTS = USAGE + ("success_calls", "failed_calls", "total_calls")
SCALE = 10 ** 10
RETRYABLE = (429, 500, 502, 503, 504, 529)
TRANSIENT = frozenset((
    "RemoteDisconnected", "IncompleteRead", "ConnectionResetError", "TimeoutError", "URLError",
))
FAILURE_KEYS = frozenset((
    "http", "valid", "failure", "request_sha", "utc_start", "utc_end",
    "latency_s", "local_input", "local_output",
))


def check(ok, code):
    if not ok:
        raise ValueError("stage3 money audit: " + code)


def money(v):
    check(isinstance(v, str) and 0 < len(v) < 64, "missing monetary value")
    d = Decimal(v)
    check(d.is_finite() and 0 <= d and abs(d.as_tuple().exponent) <= 32, "invalid monetary value")
    return Fraction(d)


def text(v):
    return format(Decimal(v.numerator) / Decimal(v.denominator), "f")


def record(s):
    obj = json.loads(s)
    check(isinstance(obj, dict) and s == json.dumps(
        obj, sort_keys=True, ensure_ascii=False, allow_nan=False, separators=(",", ":")
    ), "receipt serialization")
    return obj


def parse_ok(u):
    """Normalize the endpoint's five counters without importing its adapter."""
    cache = [u[k] for k in ("cached_tokens", "prompt_cache_hit_tokens", "cache_read_input_tokens")
             if k in u]
    check(bool(cache) and 'reasoning_tokens' in u,'unreported cache or reasoning')
    prompt = u["prompt_tokens"]
    out = u["completion_tokens"]
    thought = u.get("reasoning_tokens", 0)
    total = u["total_tokens"]
    check(all(type(i) is int and i >= 0 for i in (prompt, out, thought, total, *cache)),
          "usage counter type")
    hit = cache[0]
    check(len(set(cache)) == 1 and hit <= prompt and
          u.get("prompt_cache_miss_tokens", prompt - hit) == prompt - hit, "cache split")
    check(out <= 4096 and thought <= out and total == prompt + out, "usage conservation")
    return (prompt - hit, hit, out, thought, total)


def weight(vec):
    return 7026377 * vec[0] + 724626 * vec[1] + 18896265 * vec[2]


def hold_of(request):
    size = 300 + sum(len(m["content"].encode("utf-8")) for m in request["messages"])
    check(size <= 30000, "input bound")
    return max(Fraction(105, 1000), Fraction((8 * size + 20 * 4096) * 105, 10**8))


def read_candidate(row):
    req = record(row["request"])
    rec = record(row["answer"])
    check(sha256(row["request"].encode()).hexdigest() == rec["request_sha"], "request binding")
    held = hold_of(req)
    check(money(row["hold"]) == held, "reservation")
    status = rec["http"]
    check(type(status) is int, "HTTP status type")
    if row["status"] == "ok":
        check(status == 200 and rec["valid"] is True and rec["model"] == "step-5",
              "successful receipt metadata")
        vec = parse_ok(rec["usage"])
        check(weight(vec) > 0, "zero weight")
    else:
        transient = status == 0 and type(rec.get("failure")) is str and rec["failure"] in TRANSIENT
        check(row["status"] == "failed" and rec["valid"] is False and
              (status in RETRYABLE or transient) and set(rec) <= FAILURE_KEYS and
              rec.get("local_output", 0) == 0, "ambiguous or unretriable receipt")
        vec = None
    return held, vec, status


def verify(rows, meters, batches, allocations):
    """Check the complete ordered ledger. Result contains no request/answer text."""
    check(bool(rows and meters and batches), "no closed batches")
    used = []
    high = []
    vectors = []
    account = money(meters[0]["summary_total"])
    for i, m in enumerate(meters, 1):
        check(type(m["seq"]) is int and m["seq"] == i and m["currency"] == "CNY",
              "meter sequence or currency")
        check(money(m["summary_total"]) == account, "account total changed")
        used.append(money(m["used"]))
        # Account charges can be reversed. Admission and allocation use
        # the running high water mark, not a lower subsequent reading.
        high.append(max(high[-1], used[-1]) if high else used[-1])
        counters = tuple(m[k] for k in NCOUNTS)
        check(all(type(v) is int and v >= 0 for v in counters), "meter counter")
        if vectors:
            check(all(x >= y for x, y in zip(counters, vectors[-1])), "meter counter decreased")
            check(counters[7] - vectors[0][7] == counters[5] - vectors[0][5]
                  + counters[6] - vectors[0][6], "meter call conservation")
        vectors.append(counters)
    check(account - used[0] >= 900, "opening balance")
    check(len(used) > 1 and used[-1] == used[-2], "bill not settled")
    totals = [0] * 5
    by_http = Counter()
    successes = {}
    rowpos = 0
    last = 0
    max_exposure = Fraction(0)
    max_pending = Fraction(0)
    attempts = Counter()
    seen_success = set()
    binding = {}
    confirmed_waves = 0

    def check_ceiling(seq):
        # Interim counters may trail a barrier, but must never borrow a success,
        # a failure or any usage from an attempt not yet issued at that barrier.
        known = (*totals, len(successes), rowpos - len(successes), rowpos)
        check(all(0 <= now - base <= bound for now, base, bound in
                  zip(vectors[seq], vectors[0], known)), "charge beyond known attempts")

    def checkpoint(seq):
        # Only rejected 429s and the independently confirmed disconnects
        # may be absent from the provider's count of failed calls.
        delta = tuple(z - y for y, z in zip(vectors[0], vectors[seq]))
        check(delta[:5] == tuple(totals), "meter cost token vector")
        check(delta[5] == len(successes), "meter success attribution")
        missing = rowpos - len(successes) - delta[6]
        check(0 <= missing <= by_http[429] + by_http[0] and delta[7] == rowpos - missing,
              "failure attribution beyond 429 and confirmed disconnects")
        return missing

    for bid, b in enumerate(batches, 1):
        check(type(b["id"]) is int and b["id"] == bid, "batch sequence")
        pre, post = b["pre"], b["post"]
        check(type(pre) is int and type(post) is int and
              last + 1 <= pre < post <= len(meters), "invalid or overlapping wave")
        start, end = pre - 1, post - 1
        for seq in range(last, start + 1):
            check_ceiling(seq)
        checkpoint(start)
        slots = b["slots"]
        check(isinstance(slots, list) and 1 <= len(slots) <= 12, "wave size")
        peak = high[start] - used[0]
        pending = max(Fraction(0), Fraction(weight(totals), 10**12) - peak)
        reservation = Fraction(0)
        wave = Counter()
        questions = Counter()
        slots_seen = set()
        for slot in slots:
            rowpos += 1
            row = rows[rowpos - 1]
            check(type(row["id"]) is int and row["id"] == rowpos and row["batch"] == bid,
                  "attempt sequence")
            check(type(slot) is int and slot == rowpos, "batch membership")
            questions[row["p"]] += 1
            key = row["p"], row["arm"], row["r"], row["i"]
            check(key not in seen_success and key not in slots_seen, "duplicate issue")
            slots_seen.add(key)
            attempts[key] += 1
            check(row["attempt"] == attempts[key] <= 7, "retry index")
            check(binding.setdefault(key, row["reqsha"]) == row["reqsha"] ==
                  sha256(row["request"].encode()).hexdigest(), "retry body changed")
            check(row["response_sha"] == sha256(row["answer"].encode()).hexdigest(),
                  "answer digest")
            held, vec, status = read_candidate(row)
            reservation += held
            wave[status] += 1
            if vec is not None:
                seen_success.add(key)
                successes[rowpos] = weight(vec)
                for j in range(5):
                    totals[j] += vec[j]
        check(len(questions) <= b["lanes"] <= 3 and max(questions.values()) <= 4,
              "concurrent question bound")
        exposure = peak + pending * Fraction(13, 10) + Fraction(1, 10) + reservation
        check(exposure == money(b["exposure"]), "batch exposure")
        check(exposure < 800 and exposure < 900 and used[0] + exposure <= account,
              "new wave over warning or balance")
        max_exposure = max(max_exposure, exposure)
        max_pending = max(max_pending, pending)
        by_http.update(wave)
        for seq in range(start + 1, end + 1):
            check_ceiling(seq)
        # A missing non-exempt failure cannot borrow an unused exemption
        # from an earlier wave, even if cumulative counts would allow it.
        wave_missing = len(slots) - wave[200] - (vectors[end][6] - vectors[start][6])
        check(0 <= wave_missing <= wave[429] + wave[0], "batch failure attribution")
        if wave[0]:
            check(end >= start + 2 and meters[end - 1]["label"] == "disconnect.confirm1"
                  and meters[end]["label"] == "disconnect.confirm2", "disconnect confirmation order")
            checkpoint(end - 1)
            check(used[end - 1] == used[end] and vectors[end - 1] == vectors[end],
                  "disconnect settlement drift")
            confirmed_waves += 1
        checkpoint(end)
        last = end
    check(rowpos == len(rows) and set(attempts) == seen_success, "unclosed attempts")
    for seq in range(last, len(meters)):
        check_ceiling(seq)
    omitted = checkpoint(-1)
    # Aggregate failure counters do not distinguish which exempt status
    # went unreported. Return exact numbers only where identifiable.
    low_429 = max(0, omitted - by_http[0])
    high_429 = min(omitted, by_http[429])
    charge = max(used) - used[0]
    check(0 < charge < 900 and max(used) <= account, "hard cap or negative balance")
    units = charge * SCALE
    check(units.denominator == 1, "cash finer than allocation precision")
    check(all(type(k) is int and type(v) is int and v >= 0 for k, v in allocations.items())
          and set(allocations) == set(successes), "missing or extra allocated seats")
    denominator = sum(successes.values())
    check(denominator > 0, "no charge weights")
    prefix = 0
    distributed = 0
    for idx, mass in successes.items():
        prefix += mass
        distributed += allocations[idx]
        check(distributed == (prefix * units.numerator) // denominator, "per-seat cash mismatch")
    check(distributed == units.numerator, "allocation total")
    return {
        "status": "PASS", "differences": 0,
        "attempts": len(rows), "successes": len(successes), "failures": len(rows) - len(successes),
        "meters": len(meters), "batches": len(batches),
        "unmetered_429": low_429 if low_429 == high_429 else None,
        "unmetered_disconnects": omitted - low_429 if low_429 == high_429 else None,
        "unmetered_failures": omitted, "unmetered_429_bounds": [low_429, high_429],
        "disconnects": by_http[0], "disconnect_waves": confirmed_waves,
        "http": {str(k): v for k, v in sorted(by_http.items())},
        "usage": dict(zip(USAGE, totals)), "cash_units_1e10": distributed,
        "cash_cny": text(charge), "estimated_cny": text(Fraction(denominator, 10**12)),
        "max_exposure_cny": text(max_exposure), "max_pending_cny": text(max_pending),
        "start_used": text(used[0]), "peak_used": text(max(used)),
        "last_balance_cny": text(account - used[-1]),
    }
