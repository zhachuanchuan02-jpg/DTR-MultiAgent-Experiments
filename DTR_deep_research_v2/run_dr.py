"""Run independent questions. Failed stages resume at the uncharged turn."""
import argparse
import fcntl
from pathlib import Path

from dr_common import (ARMS, MODES, atomic, frozen, identity, load, run_dir,
                       sealed, valid, failed_record)
from env_dr import Stage
from transport_dr import BACKENDS


def execute(backend, mode, directory, resume=False, *, write_report=False):
    directory.mkdir(parents=True, exist_ok=True)
    # Keep the lock file in place so every writer opens the same inode.
    with (directory / '.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise BlockingIOError('输出目录已有任务在运行：%s' % directory) from None
        failures = _run_questions(backend, mode, directory, resume)
        if write_report:
            from report_dr import report
            report(backend, mode, directory)
        return failures


def _run_questions(backend, mode, directory, resume):
    pool, freeze = frozen(mode)
    failures = 0
    for q in pool:
        senior, parent = None, None
        for arm in ('senior', *ARMS):
            path = directory / mode / q['qid'] / (arm + '.json')
            key = identity(freeze, backend, mode, q['qid'], arm, parent)
            prior = None
            if path.exists():
                if not resume:
                    raise ValueError('已有记录，请使用 --resume 或独立输出目录')
                record = load(path)
                if valid(record, key):
                    if arm == 'senior':
                        senior, parent = record, record['sha256']
                    continue
                if not failed_record(record, key):
                    raise ValueError('记录损坏或冻结版本不同，请使用独立输出目录')
                prior = {k: record[k] for k in ('current', 'answer', 'reasoning_note',
                                               'rewrites', 'final_used', 'remaining')}
            result = Stage(q, arm, senior, prior).run(backend)
            record = sealed(dict(result, identity=key, qid=q['qid'], arm=arm))
            atomic(path, record)
            if not record['complete']:
                failures += 1
                if arm == 'senior':
                    break
            if arm == 'senior':
                senior, parent = record, record['sha256']
    return failures


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--backend', choices=BACKENDS, required=True)
    parser.add_argument('--mode', choices=MODES, default='smoke')
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    directory = args.out or run_dir(args.backend)
    try:
        failures = execute(args.backend, args.mode, directory, args.resume, write_report=True)
    except BlockingIOError as exc:
        raise SystemExit(str(exc)) from None
    if failures:
        raise SystemExit('传输失败的阶段已单独记录，请用 --resume 续跑')


if __name__ == '__main__':
    main()
