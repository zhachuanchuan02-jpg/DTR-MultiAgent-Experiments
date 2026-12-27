"""Paired high probe. Dry-run validates only the archived prefixes."""
import argparse
import subprocess
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
from types import SimpleNamespace

import pilot_v8_v2 as p
from pilot_v8_v2 import t6, transport, v
from core import exclusive, pin, read, require, sha
from quota_v8_v2 import Guard
from run_t8_v2_pilot import reply, evaluate

T6, T8 = 'T6_fact_only_high', 'T8_skeleton_pull_high'
# Keep t6.PARAM on the original low dict for p.cohort's archive check.
transport.PARAM = dict(transport.PARAM, reasoning_effort='high')
transport.CMD = ['model_reasoning_effort=high' if x == 'model_reasoning_effort=low'
                 else x for x in transport.CMD]
require('model_reasoning_effort=high' in transport.CMD, 'transport drift')


def run600(*args, **kwargs):
    kwargs['timeout'] = 600
    return subprocess.run(*args, **kwargs)


transport.subprocess = SimpleNamespace(run=run600, TimeoutExpired=subprocess.TimeoutExpired)


def cohort():
    entries = list(islice(p.cohort(), 10))
    ids = [q['id'] for q, _, _ in entries]
    require(len(set(ids)) == 10 and all(i.startswith('H') for i in ids), 'bad cohort')
    return entries


def request(arm, q, r, i, prev, snap, r2):
    if arm == T6:
        return t6.request_data(q, t6.FACT_ONLY, r, i, prev, snap, r2)
    candidates = [e['candidate'] for e, _, _ in prev if e['candidate']]
    return p.request(q, r, i, prev, snap, r2, candidates)


def run_one(w, net, guard, entry, arm):
    q, snap, r2 = entry
    folder = p.OUT/q['id']/arm
    prev = []
    for r in range(3, 6):
        req = {i: request(arm, q, r, i, prev, snap, r2) for i in t6.SEATS}
        path = folder/f'r{r}.json'
        parent = sha(prev or snap)
        if path.exists():
            row = t6.check_sha(read(path), str(path))
            require(row['parent'] == parent and len(row['items']) == 4, 'round drift')
            require(all((folder/f'r{r}s{i}.reply').exists() for i in req), 'missing reply')
            prev = row['items']
            for i, (e, _, _) in enumerate(prev, 1):
                resp = reply(folder, r, i, req[i][0], guard)
                require(e['seat'] == i and e['reply_sha'] == sha(resp['content'])
                        and e['req_sha'] == resp['request_sha'], 'reply drift')
        else:
            def fetch(i):
                return reply(folder, r, i, req[i][0], guard)
            responses = list(net.map(fetch, req))
            prev = [evaluate(w, q, r, i, req[i], resp) if arm == T8 else
                    t6.solve_and_card(w, q, r, i, resp, *req[i][1:])
                    for i, resp in zip(req, responses)]
            tokens = sum(x['usage']['total_tokens'] for x in responses)
            pin(path, t6.sealed(dict(parent=parent, items=prev, tokens=tokens)))
        if any(e['verified'] for e, _, _ in prev):
            return r


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--limit', type=int, choices=range(1, 11), default=10)
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--live', action='store_true')
    args = parser.parse_args()
    entries = cohort()
    if not args.live:
        print('Offline prefix check PASS, selected', args.limit, 'of 10')
        return
    with exclusive():
        plan = p.OUT/'plan_high_probe10.json'
        require(args.resume or not plan.exists(), 'use --resume')
        files = [*p.ROOT.glob('*.py'), *p.REF.glob('*.py'), p.ROOT/'shield.json',
                 v.ENV/'WorkerExact.lean', v.ENV/'runlean']
        pin(plan, dict(arms=[T6, T8], params=transport.PARAM, ids=[e[0]['id'] for e in entries],
                       code={str(f.relative_to(p.ROOT)): p.fhash(f) for f in files}))
        guard = Guard()
        print(v.lean_version(), flush=True)
        with v.Worker() as w, ThreadPoolExecutor(2) as net:
            for entry in entries[:args.limit]:
                for arm in (T6, T8):
                    print(entry[0]['id'], arm, run_one(w, net, guard, entry, arm), flush=True)


if __name__ == '__main__':
    main()
