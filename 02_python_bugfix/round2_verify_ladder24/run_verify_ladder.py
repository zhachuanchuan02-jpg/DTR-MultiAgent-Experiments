"""One senior and three clean starts per task. No access to private tests."""
import argparse
import difflib
import fcntl
import time
import zipfile
from concurrent.futures import ThreadPoolExecutor

import quota
import transport
from common import guard, load, save, editable
from ladder import RUN, ARMS, ALL, BadPatch, trial, verified, exact_pass, digest, expected


def handoff(arm, s):
    if arm == 'C_loose' and s['loose_pass']:
        return dict(diff=s['diff'], visible_output=s['visible_output'])
    if arm == 'C_strict' and s['repro_verified']:
        data = dict(repro_test=s['repro_test'], repro_trace=s['repro_trace'])
        if s['strict_pass'] and s['loose_pass']:
            data['diff'] = s['diff']
        return data
    return {}


def prompt(t, files, arm, s):
    msg = dict(bug=t['title'], files=files, visible=t['visible'],
               instruction='Fix the bug. Only edit supplied package files. Return one JSON action. '
               'Use {"action":"test" or "submit","edits":[{"file":"path","old":"unique literal","new":"replacement"}]} '
               'or use "diff" with a unified git patch instead of edits. Always start from original files. '
               'test gives feedback, submit ends. Last valid patch stands. 8 pytest calls total. '
               'Visible tests cost one, then a verified reproducer costs one if visible passes. '
               'No explanations, hints, test tampering or unrelated edits.')
    if arm == 'senior':
        msg['first'] = ('Before fixing, return {"action":"repro","code":"..."} for standalone '
                        'repro_test.py. Exercise the bug with a pytest test function and assert '
                        'correct behavior. It must fail by assertion on the original. One retry.')
    else:
        data = handoff(arm, s)
        if data:
            msg['assets'] = data
    return msg


def patch(a, files):
    if 'diff' in a:
        if not isinstance(a['diff'], str) or not a['diff'].strip():
            raise BadPatch
        return a['diff']
    changed = files.copy()
    if not isinstance(a.get('edits'), list):
        raise BadPatch
    for e in a['edits']:
        if not isinstance(e, dict) or not all(isinstance(e.get(k), str) for k in ('file','old','new')):
            raise BadPatch
        f, old = e['file'], e['old']
        if f not in changed or not old or changed[f].count(old) != 1:
            raise BadPatch
        changed[f] = changed[f].replace(old, e['new'], 1)
    diff = ''.join(line if line.endswith('\n') else line+'\n\\ No newline at end of file\n'
                   for f in files for line in difflib.unified_diff(
                       files[f].splitlines(True), changed[f].splitlines(True), 'a/'+f, 'b/'+f))
    if not diff:
        raise BadPatch
    return diff


def gate(start):
    guard(32_000_000)
    quota.enforce(start, quota.meter())
    return quota.WINDOW - (time.time()-start)


def seat(t, files, arm, senior, ref, start):
    window = gate(start)
    end = time.monotonic() + min(180, window)
    row = dict(diff='', runs=0, tokens=0, repro_verified=False, loose_pass=False,
               strict_pass=False, visible_output='', source=digest(senior))
    history = [prompt(t, files, arm, senior)]
    attempts = 0
    code, nodes = '', {}
    if arm == 'C_strict' and senior['repro_verified']:
        code, nodes = senior['repro_test'], senior['repro_nodes']

    def remaining():
        gate(start)
        left = end-time.monotonic()
        if left <= 0:
            raise TimeoutError
        return left

    def run(diff='', repro='', baseline=None):
        timeout = min(15, remaining())
        row['runs'] += 1
        return trial(t, diff, repro, baseline, timeout)

    try:
        while row['runs'] < 8 and row['tokens'] < 6000:
            first = arm == 'senior' and not code and attempts < 2
            history.append(dict(next='repro' if first else 'test or submit', runs_left=8-row['runs']))
            remaining()
            left = 6000-row['tokens']
            a, n = transport.turn(history, left, end)
            if n > left:
                row['over_budget_discarded'] = n
                break
            row['tokens'] += n
            remaining()
            history.append(dict(reply=a))
            if first:
                attempts += 1
                src = a.get('code')
                if a.get('action') != 'repro' or not isinstance(src,str) or not src.strip():
                    history.append('Expected a repro action with code.')
                    continue
                r = run(repro=src)
                if verified(r):
                    code = src
                    nodes = {name:'passed' for name in r['nodes']}
                    row.update(repro_verified=True, repro_test=code, repro_trace=r['out'], repro_nodes=nodes)
                history.append(dict(verified=bool(code), output=r['out']))
                continue
            if a.get('action') not in ('test','submit'):
                history.append('Expected test or submit with edits or diff.')
                continue
            try:
                diff = patch(a, files)
                r = run(diff, baseline=ref)
            except BadPatch:
                history.append('Invalid patch. Use exact unique replacements against original files.')
                continue
            loose = exact_pass(r, ref)
            row.update(diff=diff, loose_pass=loose, visible_output=r['out'], strict_pass=False)
            feedback = dict(visible=r['out'], passed=loose)
            if loose and code and row['runs'] < 8:
                check = run(diff, code, nodes)
                feedback.update(repro=check['out'], repro_pass=exact_pass(check, nodes))
                row['strict_pass'] = row['repro_verified'] and feedback['repro_pass']
            history.append(feedback)
            if a['action'] == 'submit':
                break
    except TimeoutError:
        row['timeout'] = True
    return row


def live(tasks, resume):
    RUN.mkdir(exist_ok=True)
    with (RUN/'lock').open('a') as lock, ThreadPoolExecutor(2) as workers:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        path = RUN/'plan.json'
        if (RUN/'frozen.json').exists() or resume != path.exists():
            raise RuntimeError('frozen or wrong resume mode')
        if not resume:
            if any(RUN.glob('*/senior.json')):
                raise RuntimeError('existing rows')
            save(path, dict(count=len(tasks), pool=digest(tasks), start=time.time()))
        plan = load(path)
        if plan['pool'] != digest(tasks) or plan['count'] != len(tasks):
            raise RuntimeError('batch changed')
        start = plan['start']
        for t in tasks:
            folder = RUN/t['id']
            if all((folder/(a+'.json')).exists() for a in ALL):
                source = digest(load(folder/'senior.json'))
                if any(load(folder/(a+'.json'))['source'] != source for a in ARMS):
                    raise RuntimeError('senior changed')
                continue
            gate(start)
            base = trial(t)
            ref = base.get('nodes', {})
            if (base['rc'] or not base['intact'] or sorted(ref) != base.get('collected')
                    or len(expected(ref)) != t['old_passed']
                    or set(ref.values()) - {'passed','skipped','xfail'}):
                raise RuntimeError('visible baseline changed')
            with zipfile.ZipFile('bases/'+t['id']+'.zip') as z:
                files = {f:z.read(f).decode() for f in t['files'] if editable(f)}

            def execute(arm, senior):
                target = folder/(arm+'.json')
                if target.exists():
                    row = load(target)
                    if row['source'] != digest(senior):
                        raise RuntimeError('senior changed')
                    return row
                row = seat(t, files, arm, senior, ref, start)
                save(target, row)
                gate(start)
                return row

            senior = execute('senior', None)
            pending = [workers.submit(execute, arm, senior) for arm in ARMS]
            for job in pending:
                job.result()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--live', action='store_true')
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--limit', type=int, choices=range(1,25), default=24)
    args = parser.parse_args()
    tasks = load('pool24.json')[:args.limit]
    if args.live:
        live(tasks, args.resume)
    else:
        print('dry-run', len(tasks), ALL, 'bytes', guard())
