"""Four simultaneous seats per round. No transport unless explicitly live."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import pilot_v8_v2 as p
from core import canonical, exclusive, pin, put, read, require, sha
from pilot_v8_v2 import t6, transport, v
from quota_v8_v2 import Guard


def reply(folder, r, i, data, guard):
    stem = folder/f'r{r}s{i}'
    pin(stem.with_suffix('.input'), data)
    path = stem.with_suffix('.reply')
    digest = sha(canonical(dict(messages=[dict(role='user', content=data['prompt'])], **transport.PARAM)))
    if path.exists():
        obj = read(path)
        require(obj['request_sha'] == digest, 'request drift')
        return obj
    # One durable reservation per slot, including interrupted calls. No automatic retries.
    guard.reserve()
    with stem.with_suffix('.attempt').open('x') as f:
        f.write(digest)
    content, usage = transport.invoke(data['prompt'])
    obj = dict(content=content, usage=usage, finish='stop', request_sha=digest)
    put(path, obj)
    return obj


def evaluate(w, q, r, i, req, response):
    data, vis, pub, me, prior, sk = req
    item = t6.solve_and_card(w, q, r, i, response, vis, pub, me, prior)
    e, private, card = item
    proof = t6.parse(response['content'])['proof']
    fid = f'L{r}{i}'
    visible = dict(vis)
    if fid in private['own']:
        visible[fid] = private['own'][fid]
    e.update(dispatch=sk, fill=None, candidate=None, filter=None, strict=False, loose=False,
             constants=p.direct(e['full']) if e['verified'] else [])
    if sk:
        if fid in visible:
            e['fill'] = p.fills(w, q, sk, fid, visible)
        if e['verified']:
            e['strict'], e['loose'] = p.continued(sk['code'], proof)
    if r < 5 and not e['quarantined'] and not e['verified'] and p.HOLE.search(proof):
        candidate, e['filter'] = p.skeleton(w, q, proof, visible)
        if candidate:
            e['candidate'] = dict(candidate, seat=i, round=r)
    return item


def run_one(w, net, guard, entry, folder):
    q, snap, r2 = entry
    prev = []
    for r in range(3, 6):
        candidates = [e['candidate'] for e, _, _ in prev if e['candidate']]
        reqs = [p.request(q,r,i,prev,snap,r2,candidates) for i in t6.SEATS]
        path = folder/f'r{r}.json'
        parent = sha(prev or snap)
        if path.exists():
            saved = t6.check_sha(read(path), path.name)
            require(saved['parent'] == parent and len(saved['items']) == 4, 'round drift')
            for i in t6.SEATS:
                require((folder/f'r{r}s{i}.reply').exists(), 'missing sealed reply')
        def fetch(i):
            return reply(folder, r, i, reqs[i-1][0], guard)
        responses = list(net.map(fetch, t6.SEATS))
        if path.exists():
            items = saved['items']
            for (e, _, _), resp in zip(items, responses):
                require(e['reply_sha'] == sha(resp['content']) and e['req_sha'] == resp['request_sha'], 'reply drift')
        else:
            items = [evaluate(w,q,r,i,reqs[i-1],responses[i-1]) for i in t6.SEATS]
            pin(path, t6.sealed(dict(parent=parent, items=items, tokens=sum(
                x['usage']['total_tokens'] for x in responses))))
        prev = items
        if any(e['verified'] for e, _, _ in items):
            return r
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--limit', type=int, default=30, choices=range(1,31))
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--live', action='store_true')
    args = parser.parse_args()
    entries = list(p.cohort())
    require(len(entries)==30, 'cohort size')
    if not args.live:
        print('Offline prefix check PASS, selected',args.limit,'of 30')
        return
    with exclusive():
        plan = p.OUT/'plan.json'
        require(args.resume or not plan.exists(), 'use --resume')
        pin(plan, dict(arm=p.ARM, params=t6.PARAM, ids=[q['id'] for q,_,_ in entries],
                       code={str(f.relative_to(p.ROOT)):p.fhash(f) for f in [
                           *p.ROOT.glob('*.py'), *p.REF.glob('*.py'), p.ROOT/'shield.json',
                           p.ROOT/'lean_env/WorkerExact.lean', p.ROOT/'lean_env/runlean']}))
        guard = Guard()
        print(v.lean_version(), flush=True)
        with v.Worker() as w, ThreadPoolExecutor(4) as net:
            for entry in entries[:args.limit]:
                pid = entry[0]['id']
                win = run_one(w,net,guard,entry,p.OUT/pid/p.ARM)
                print(pid, 'first',win, flush=True)
        from report_v8_v2 import report
        report()


if __name__ == '__main__':
    main()
