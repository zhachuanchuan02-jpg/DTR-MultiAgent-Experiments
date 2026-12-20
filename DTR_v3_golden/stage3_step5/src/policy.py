"""Stage 3. Fixed single-decision policies, no training and no side effects.

Only the 8 prefix events and a pre-drawn pair are input. Neither outcome nor
question metadata enters the design vector. Public indices are one based.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import hashlib
import json
import math

POLICIES = ("Keep", "Reset4", "Random2", "Whom", "When", "Control")
SEATS = (1, 2, 3, 4)
ACTIONS = tuple(a for k in range(5) for a in combinations(SEATS, k))
PAIRS = tuple(combinations(SEATS, 2))
FEATURES = ("no_proof", "cut", "error_twice", "shared_route", "private",
            "no_route", "same_action")
GROUPS = {
    "algebra": "ring ring_nf linear_combination field_simp polyrith",
    "arithmetic": "nlinarith linarith omega norm_num interval_cases decide positivity",
    "structure": "rcases cases induction by_cases constructor obtain ext",
    "rewriting": "simp simp_all simpa rw rwa unfold change subst",
    "apply": "exact apply refine exact_mod_cast",
    "search": "grind aesop tauto",
}
TAGS = {t: k for k, names in GROUPS.items() for t in names.split()}
POLICY_SHA256 = "dc80c185a258892940d7ce9daff555fd95ad8a65e73929c90e696bad09eb31d2"


def code(a):
    return "".join(map(str, a)) or "-"


@lru_cache(maxsize=1)
def weights():
    data = (Path(__file__).resolve().parents[1] / "data/policy.json").read_bytes()
    if hashlib.sha256(data).hexdigest() != POLICY_SHA256:
        raise ValueError("policy checksum")
    params = json.loads(data)
    features = (["bias"] + ["mean_" + x for x in FEATURES]
                + ["contrast_" + x for x in FEATURES]
                + ["dose" + str(k) for k in SEATS] + ["int_" + x for x in FEATURES])
    if (params["feature_order"] != features or params["features"] != list(FEATURES)
            or params["action_order"] != [code(a) for a in ACTIONS]
            or params["advanced_cut"] != 0.03 or params["penalty_per_seat"] != 0.005
            or len(params["weights"]) != 26):
        raise ValueError("policy specification")
    return tuple(params["weights"])


def _check(events, draw):
    if (len(draw) != 2 or any(type(i) is not int for i in draw)
            or tuple(sorted(draw)) not in PAIRS):
        raise ValueError("expected a pair of different seats in 1..4")
    if (len(events) != 8 or any(type(e["round"]) is not int or type(e["seat"]) is not int
                                for e in events)
            or {(e["round"], e["seat"]) for e in events}
            != {(r, i) for r in (1, 2) for i in SEATS}):
        raise ValueError("exactly two four-seat prefix rounds required")


def _family(tokens):
    return next((TAGS[t] for t in tokens if t in TAGS), "other" if tokens else "")


def features(events):
    """Same ordered 4 by 7 matrix as the frozen cross-fit."""
    _check(events, (1, 2))
    slots = {(e["round"], e["seat"]): e for e in events}
    counts = Counter(_family(slots[2, s]["tactics"]) for s in SEATS)
    matrix = []
    for seat in SEATS:
        a, b = slots[1, seat], slots[2, seat]
        group = _family(b["tactics"])
        matrix.append([
            sum(not e["attempted"] for e in (a, b)) / 2,
            sum(e["finish"] == "length" for e in (a, b)) / 2,
            int(bool(a["error"]) and a["error"] == b["error"]),
            int(bool(group) and counts[group] > 1),
            int(any((e["lemma"] or {}).get("ok") and not e["shared"] for e in (a, b))),
            int(not group),
            int(a["has_action"] and a["action"] == b["action"]),
        ])
    return matrix


def _score(matrix, coef):
    # Preserve the original float64 dot and expit, including their operation order.
    import numpy as np
    from scipy.special import expit
    x = np.asarray(matrix, dtype=np.float64)
    beta = np.asarray(coef, dtype=np.float64)
    mu = x.mean(axis=0)
    out = {}
    for a in ACTIONS:
        k = len(a)
        contrast = (x[np.asarray(a, dtype=int) - 1] - mu).sum(axis=0) / 2
        design = np.concatenate(([1], mu, contrast, [k == j for j in SEATS], mu * k / 4))
        out[a] = float(expit(design @ beta))
    return out


def _select(q, draw):
    # max returns the first maximum. ACTIONS is ordered by size then lexicographically.
    whom = max(PAIRS, key=q.__getitem__)
    when = sum(q[a] for a in PAIRS) / 6 - q[()] >= 0.03
    utility = {a: q[a] - 0.005 * len(a) for a in ACTIONS}
    best = max(ACTIONS, key=utility.__getitem__)
    control = best if utility[best] - utility[()] >= 0.03 else ()
    return {"Keep": [], "Reset4": list(SEATS), "Random2": list(draw),
            "Whom": list(whom), "When": list(draw) if when else [],
            "Control": list(control)}


def decide(events, draw):
    _check(events, draw)
    return _select(_score(features(events), weights()), draw)


# Independent replay uses row sorting, a scalar feature constructor, another
# enumeration of subsets, an expanded logit, and explicit tuple tie-breaking.
def _audit_score(events, coef):
    ordered = sorted(events, key=lambda e: (e["seat"], e["round"]))
    pairs = list(zip(ordered[::2], ordered[1::2]))

    def route(e):
        for t in e["tactics"]:
            for family, names in GROUPS.items():
                if t in names.split():
                    return family
        return "other" if e["tactics"] else None

    types = [route(e) for _, e in pairs]
    vector = {}
    for i, (x, y) in enumerate(pairs, 1):
        route2 = types[i - 1]
        vector[i] = (
            1 - (bool(x["attempted"]) + bool(y["attempted"])) * 0.5,
            (int(x["finish"] == "length") + int(y["finish"] == "length")) * 0.5,
            bool(x["error"]) and y["error"] == x["error"],
            route2 is not None and types.count(route2) >= 2,
            any(bool(s["lemma"] and s["lemma"].get("ok")) for s in (x, y) if not s["shared"]),
            route2 is None,
            x["action"] == y["action"] and bool(x["has_action"]),
        )
    means = [sum(column) / 4 for column in zip(*vector.values())]
    results = {}
    for bits in range(16):
        subset = tuple(i + 1 for i in range(4) if bits & (1 << i))
        k = len(subset)
        terms = [coef[0], coef[14 + k] if k else 0]
        for j, mean in enumerate(means):
            terms.append(mean * coef[1 + j])
            terms.append((sum(vector[i][j] for i in subset) - k * mean) * coef[8 + j] / 2)
            terms.append(mean * coef[19 + j] * k / 4)
        results[subset] = 1 / (1 + math.exp(-math.fsum(terms)))
    return results


def audit_decide(events, draw):
    _check(events, draw)
    scores = _audit_score(events, weights())
    halves = [m for m in scores if len(m) == 2]
    pick = min(halves, key=lambda m: (-scores[m], m))
    switch = math.fsum(scores[m] for m in halves) / 6 >= scores[()] + 0.03
    penalty, _, chosen = min((0.005 * len(m) - prob, len(m), m)
                             for m, prob in scores.items())
    if -penalty < scores[()] + 0.03:
        chosen = ()
    return dict(Keep=[], Reset4=[1, 2, 3, 4], Random2=list(draw), Whom=list(pick),
                When=list(draw) if switch else [], Control=list(chosen))
