"""Freeze a complete planned batch before opening any private reference."""
import fcntl
from pathlib import Path
from common import load, save, apply, guard
from ladder import RUN, ALL, ARMS, digest, workspace, BadPatch, checked, exact_pass


def freeze(tasks, run):
    plan = load(run/'plan.json')
    tasks = tasks[:plan['count']]
    if not tasks or plan['count'] != len(tasks) or plan['pool'] != digest(tasks):
        raise RuntimeError('wrong pool')
    rows = {t['id']:{a:load(run/t['id']/(a+'.json')) for a in ALL} for t in tasks}
    if len(rows) != len(tasks) or any(
            any(r[a]['source'] != digest(r['senior']) for a in ARMS)
            or any(not isinstance(x['diff'], str) for x in r.values()) for r in rows.values()):
        raise RuntimeError('invalid submissions')
    frozen = dict(pool=plan['pool'], rows=rows, sha256=digest(rows))
    path = run/'frozen.json'
    if path.exists():
        if load(path) != frozen:
            raise RuntimeError('freeze mismatch')
    else:
        save(path, frozen)
    return tasks, load(path)


def evaluate(t, row, private):
    d = private/t['id']
    refs = load(d/'expected.json')
    score = dict(patch=bool(row['diff']), visible=False, regression=False)
    if not score['patch']:
        return score
    for key, name in [('visible','old'), ('regression','gold')]:
        try:
            with workspace(t, row['diff']) as w:
                args = t[key]
                if key == 'regression':
                    apply(w, (d/'test.patch').read_text())
                    args = args + load(d/'nodes.json')
                ref = refs[name]
                score[key] = exact_pass(checked(w, args, ref), ref)
        except BadPatch:
            return dict(score, invalid=True)
    return score


def main(tasks, run=RUN, private=Path('hidden')):
    guard()
    with (run/'lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        tasks, frozen = freeze(tasks, run)
        scores = {}
        for t in tasks:
            rows = frozen['rows'][t['id']]
            scores[t['id']] = {a:evaluate(t, rows[a], private) for a in ALL}
        save(run/'scores.json', dict(sha256=frozen['sha256'], scores=scores))


if __name__ == '__main__':
    main(load('pool24.json'))
