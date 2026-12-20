"""Synthetic, in-memory receipt and reconciliation regressions. Run with ./py."""
import sys
sys.dont_write_bytecode = True


def offline(event, args):
    if event.startswith("socket.") or event in ("subprocess.Popen", "os.system", "os.posix_spawn"):
        raise RuntimeError("offline finance test")


sys.addaudithook(offline)
from hashlib import sha256
import json
import audit_money as audit


def canonical(v):
    return json.dumps(v, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def digest(s):
    return sha256(s.encode()).hexdigest()


def readout(seq, label, count, failures, used):
    return dict(seq=seq, label=label, used=used, summary_total="1100", currency="CNY",
                input_tokens=6000 + count * 60, cache_read_tokens=2000 + count * 20,
                output_tokens=4000 + count * 40, reasoning_tokens=1500 + count * 15,
                total_tokens=12000 + count * 120, success_calls=100 + count,
                failed_calls=7 + failures, total_calls=107 + count + failures)


def fixture(reason="RemoteDisconnected", billed=1):
    # One dropped connection, one 429, one 503, one success, then three
    # successful retries. Number of billed failures must be 1, 2, or 3.
    rows = []
    for index, http in enumerate((0, 429, 503, 200, 200, 200, 200), 1):
        i = (index - 1) % 4 + 1
        batch = 1 if index <= 4 else 2
        req = canonical({"messages": [{"content": "synthetic " + str(i)}]})
        rec = dict(valid=(http == 200), http=http, request_sha=digest(req))
        if http == 200:
            rec.update(model="step-5", usage=dict(prompt_tokens=80, cached_tokens=20,
                       completion_tokens=40, reasoning_tokens=15, total_tokens=120))
        else:
            rec.update(failure=reason if not http else "HTTPError")
        rep = canonical(rec)
        rows.append(dict(id=index, p="synthetic", arm="prefix", r=1, i=i, attempt=batch,
                         batch=batch, request=req, answer=rep, reqsha=digest(req), hold="0.105",
                         response_sha=digest(rep), status="ok" if http == 200 else "failed"))
    meters = [
        readout(1, "before", 0, 0, "100"),
        readout(2, "after", 0, 0, "100"),
        readout(3, "disconnect.confirm1", 1, billed, "100.01"),
        readout(4, "disconnect.confirm2", 1, billed, "100.01"),
        readout(5, "before", 1, billed, "100.01"),
        readout(6, "after", 4, billed, "100.04"),
        readout(7, "close", 4, billed, "100.04"),
    ]
    batches = [
        dict(id=1, pre=1, post=4, slots=[1, 2, 3, 4], lanes=1, exposure="0.52"),
        dict(id=2, pre=5, post=6, slots=[5, 6, 7], lanes=1, exposure="0.425"),
    ]
    return rows, meters, batches, {i: 100000000 for i in (4, 5, 6, 7)}


def alter(row, **fields):
    rec = json.loads(row["answer"])
    rec.update(fields)
    row["answer"] = canonical(rec)
    row["response_sha"] = digest(row["answer"])


def run():
    seen = []
    for reason in ("RemoteDisconnected", "IncompleteRead", "ConnectionResetError",
                   "TimeoutError", "URLError"):
        for billed in (1, 2, 3):
            report = audit.verify(*fixture(reason, billed))
            if not (report["status"] == "PASS" and report["differences"] == 0
                    and report["disconnects"] == report["disconnect_waves"] == 1
                    and report["successes"] == 4 and report["usage"]["total_tokens"] == 480
                    and report["unmetered_failures"] == 3 - billed
                    and report["unmetered_429"] == {1: 1, 2: None, 3: 0}[billed]):
                raise AssertionError("mismatched disconnection totals")
            seen.append((reason, billed))

    negative = []

    def reject(example):
        try:
            audit.verify(*example)
        except ValueError:
            negative.append(1)
        else:
            raise AssertionError("invalid ledger accepted")

    for edit in [
        dict(http=403), dict(http=400), dict(http=401), dict(http=404),
        dict(http=408), dict(http=0.0), dict(http=False), dict(valid=0), dict(valid=True),
        dict(failure="HTTPError"), dict(failure="RemoteDisconnected "), dict(failure=""),
        dict(failure="ConnectionError"), dict(failure="ValueError"), dict(failure="OSError"),
        dict(usage={}), dict(usage=None), dict(usage={"prompt_tokens": 1}),
        dict(prompt_tokens=1), dict(total_tokens=1), dict(local_output=1), dict(content="x"),
    ]:
        x = fixture()
        alter(x[0][0], **edit)
        reject(x)
    reject(fixture(billed=0))
    reject(fixture(billed=4))
    for j, k, v in (
        (2, "label", "after"), (3, "label", "after"),
        (2, "label", "disconnect.confirm2"), (3, "label", "disconnect.confirm1"),
        (2, "used", "100.009"), (3, "used", "100.011"),
        (2, "input_tokens", 6059), (2, "output_tokens", 4039),
        (2, "reasoning_tokens", 1514), (2, "cache_read_tokens", 2019),
        (2, "total_tokens", 12119), (3, "total_tokens", 12121),
        (1, "input_tokens", 6061), (5, "reasoning_tokens", 1561),
        (6, "total_tokens", 12481),
    ):
        x = fixture()
        x[1][j][k] = v
        reject(x)
    x = fixture(billed=2)
    x[1][2] = readout(3, "disconnect.confirm1", 1, 1, "100.01")
    reject(x)
    x = fixture()
    x[1][2] = readout(3, "disconnect.confirm1", 0, 1, "100.01")
    reject(x)
    x = fixture()
    x[2][0]["post"] = 3
    reject(x)
    x = fixture()
    x[2][0]["post"] = 5
    reject(x)
    # Borrowing a prior billed 429 cannot excuse an unmetered 503.
    x = fixture(billed=3)
    rows, meters, groups, paid = x
    rows.append(dict(rows[4], id=8, batch=3, attempt=3))
    err = canonical(dict(http=503, failure="HTTPError", valid=False, request_sha=rows[4]["reqsha"]))
    rows[4].update(status="failed", answer=err, response_sha=digest(err))
    paid[8] = paid.pop(5)
    groups.append(dict(id=3, slots=[8], pre=7, post=8, lanes=1, exposure="0.235"))
    meters[5:] = [readout(6, "after", 3, 3, "100.03"),
                  readout(7, "before", 3, 3, "100.03"),
                  readout(8, "after", 4, 3, "100.04"),
                  readout(9, "close", 4, 3, "100.04")]
    reject(x)
    for m in meters[5:]:
        m["failed_calls"] += 1
        m["total_calls"] += 1
    if audit.verify(*x)["differences"]:
        raise AssertionError("fully billed failure rejected")
    seen.append(("recovered third wave", 4))
    print(json.dumps({"disconnect_finance": "PASS", "allowed": len(seen),
                      "rejected": len(negative), "network_calls": 0}, sort_keys=True))


if __name__ == "__main__":
    run()
