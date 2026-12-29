"""Read-only replay of the 150 eligible primary blocks, plus synthetic edge cases."""
import sys
sys.dont_write_bytecode = True


def offline(event, args):
    if event.startswith("socket.") or event in ("subprocess.Popen", "os.system", "os.posix_spawn"):
        raise RuntimeError("policy tests are offline")


sys.addaudithook(offline)
from pathlib import Path
import csv
import json
import hashlib
import math
import itertools
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import policy as pol
import paired_stats as stats

MAIN = ROOT.parent / "main_step5"
RECOVERY = MAIN / "recovery_22482"
REF = RECOVERY / "candidate_rebuilt"


def require(cond):
    if not cond:
        raise AssertionError("decision or paired test regression")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rows(name):
    with (REF / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


def rejects(fn, *args):
    try:
        fn(*args)
    except (ValueError, KeyError):
        return
    raise AssertionError("bad input accepted")


def check_policy():
    index = RECOVERY / "SHA256SUMS"
    require(digest(index) == "8ef27056b8722dcf6e48bb72a024242df487544d1d77aa79782b3b3847500bdc")
    hashes = {s[66:]: s[:64] for s in index.read_text().splitlines()}

    def checked(path):
        require(digest(path) == hashes[str(path.relative_to(MAIN))])
        return json.loads(path.read_bytes()) if path.suffix == ".json" else None

    for name in ("features", "decisions", "predictions"):
        checked(REF / (name + ".csv"))
    subjects = checked(MAIN / "data/selection.json")
    cv = checked(REF / "validation.json")
    require(digest(ROOT / "data/policy.json") == pol.POLICY_SHA256 == cv["model"])
    require(digest(ROOT / "data/prior.json") == "d7c36006046fa4a687097f93b7c7ea6a05bc5c8b504ce2f767f485071a8e00d8")
    prior = json.loads((ROOT / "data/prior.json").read_text())
    require(prior["choices"] == list(pol.POLICIES))
    fold = {p: f for f in cv["folds"] for p in f["validation"]}
    predictions = {(e["p"], e["action"]): float(e["prediction"]) for e in rows("predictions")}
    recorded = {(e["p"], e["policy"]): e["choice"] for e in rows("decisions")}
    expected = {(t["p"], int(t["seat"])): [float(t[k]) for k in pol.FEATURES] for t in rows("features")}
    require(len(predictions) == 2400 and len(recorded) == 900 and len(expected) == 600)
    require(len(fold) == 150 and set(fold) == set(subjects["selected"]))
    gap = {"crossfit": 0, "scalar_crossfit": 0, "scalar_frozen": 0}
    for pid in subjects["selected"]:
        data = checked(MAIN / "data/blocks" / pid / "prefix.json")
        require(not data["solved"])
        events = data["events"]
        x = pol.features(events)
        require(all(v == expected[pid, i] for i, v in enumerate(x, 1)))
        draw = sorted(subjects["allocation"][pid]["mask_order"][:2])
        coef = fold[pid]["weights"]
        q = pol._score(x, coef)
        q2 = pol._audit_score(events, coef)
        fixed = pol._score(x, pol.weights())
        scalar = pol._audit_score(events, pol.weights())
        for a in pol.ACTIONS:
            target = predictions[pid, pol.code(a)]
            gap["crossfit"] = max(gap["crossfit"], abs(q[a] - target))
            gap["scalar_crossfit"] = max(gap["scalar_crossfit"], abs(q2[a] - target))
            gap["scalar_frozen"] = max(gap["scalar_frozen"], abs(fixed[a] - scalar[a]))
        for name, chosen in pol._select(q, draw).items():
            require(pol.code(chosen) == recorded[pid, name])
        live = pol.decide(events, draw)
        require(live == pol.audit_decide(list(reversed(events)), draw))
        for pair in pol.PAIRS:
            require(pol._select(fixed, pair) == pol.audit_decide(events, pair))
    require(max(gap.values()) < 1e-12)
    for rec in prior["positions"]:
        require(pol.decide(events, rec["draw"]) == pol.audit_decide(events, rec["draw"]))
    for bad in ([0, 1], [2, 2], [2], [True, 2], [1, 5]):
        rejects(pol.decide, events, bad)
        rejects(pol.audit_decide, events, bad)
    for bad in [events[:7], events + events[:1], events[:7] + events[:1],
                events[:7] + [dict(events[7], round=3)]]:
        rejects(pol.decide, bad, draw)
        rejects(pol.audit_decide, bad, draw)
    q = {k: .25 for k in pol.ACTIONS}
    require(pol._select(q, [2, 4]) == dict(Keep=[], Reset4=[1, 2, 3, 4], Random2=[2, 4],
                                            Whom=[1, 2], When=[], Control=[]))
    for pair in pol.PAIRS:
        q[pair] = .29
    q[(3, 4)] = .33
    require(pol._select(q, [2, 4]) == dict(Keep=[], Reset4=[1, 2, 3, 4], Random2=[2, 4],
                                            Whom=[3, 4], When=[2, 4], Control=[3, 4]))
    q[(4,)] = .48
    require(pol._select(q, draw)["Control"] == [4])
    return {"primary_prefixes": len(fold), "prefix_features": len(expected) * 7,
            "fold_predictions": len(predictions), "fold_decisions": len(recorded),
            "frozen_predictions": len(fold) * 16, "frozen_decisions_all_pairs": len(fold) * 6 * 6,
            "max_abs_error": gap, "positions": len(prior["positions"]), "mismatches": 0}


def check_stats():
    require(stats.compare([])["status"] == "NO_ELIGIBLE")
    def row(i, **values):
        return dict(p=str(i), **{k: values.get(k, 0) for k in stats.NAMES})
    rows = [row(i, Whom=1, When=int(i < 5), Control=int(i < 2)) for i in range(6)]
    out = stats.compare(rows)
    require(out["path_a_sha256"] == out["path_b_sha256"])
    for k, num in zip(stats.PRIMARY, (3/64, 2/32, 1/4)):
        require(out["contrasts"][k]["holm"] == num)
    for value in (0, 1):
        tied = [row(i, **{k: value for k in stats.NAMES}) for i in range(80)]
        result = stats.compare(tied)
        require(all(t["p"] == 1 and t["holm"] == 1 and t["ci95"] == [0, 0]
                    for t in result["contrasts"].values()))
    anti = stats.compare([row(i, Random2=1) for i in range(80)])
    require(all(t["p"] == 1 and t["ci95"] == [-1, -1] for t in anti["contrasts"].values()))
    allwin = stats.compare([row(i, Whom=1, When=1, Control=1) for i in range(80)])
    require(all(t["holm"] == 3 / (2 ** 80) and t["ci95"] == [1, 1]
                for t in allwin["contrasts"].values()))
    for bad in (rows + rows, [{"p": "incomplete"}], [row(0, Keep=2)], [row(i) for i in range(81)]):
        rejects(stats.compare, bad)
    cases = 0
    for n in range(1, 6):
        for w in range(n + 1):
            for l in range(n + 1 - w):
                data = [row(i, Random2=(w <= i < w + l), Whom=(i < w)) for i in range(n)]
                test = stats.compare(data)["contrasts"]["Whom"]
                d = [int(r["Whom"]) - int(r["Random2"]) for r in data]
                atoms = sorted(sum(s) / n for s in itertools.product(d, repeat=n))
                quant = [atoms[math.ceil(len(atoms) * k / 40) - 1] for k in (1, 39)]
                require(test["ci95"] == quant)
                outcomes = list(itertools.product((0, 1), repeat=w+l))
                require(test["p"] == sum(sum(q) >= w for q in outcomes) / len(outcomes))
                cases += 1
    return {"exhaustive_small_tables": cases, "known_holm": [3/64, 2/32, 1/4],
            "empty_and_extreme_samples": True, "differences": 0}


if __name__ == "__main__":
    result = {"policy": check_policy(), "paired_stats": check_stats(), "status": "PASS"}
    text = json.dumps(result, sort_keys=True, indent=2, allow_nan=False)
    (ROOT / "offline/policy_tests.json").write_text(text + "\n")
    print(text)
