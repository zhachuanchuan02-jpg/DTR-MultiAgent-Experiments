"""Run independent questions. Failed stages resume at the uncharged turn."""
import argparse
import fcntl
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from dr_common import (ARMS, MODES, atomic, frozen, identity, load, run_dir,
                       sealed, valid, failed_record)
from env_dr import Stage
from report_dr import report
from transport_dr import BACKENDS


def _run_question(q, backend, mode, directory, resume, freeze, print_lock):
    failures = 0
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
    with print_lock:
        print(f"DONE {q['qid']} failures={failures}", flush=True)
    return failures


def execute(backend, mode, directory, resume=False, *, workers=6):
    directory.mkdir(parents=True, exist_ok=True)
    # Keep the lock file in place so every writer opens the same inode.
    with (directory / '.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise BlockingIOError('输出目录已有任务在运行：%s' % directory) from None
        pool, freeze = frozen(mode)
        print_lock = threading.Lock()
        with ThreadPoolExecutor(max_workers=workers) as executor:
            futures = [executor.submit(_run_question, q, backend, mode, directory,
                                       resume, freeze, print_lock) for q in pool]
            failures = sum(future.result() for future in futures)
        report(backend, mode, directory)
        return failures


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--backend', choices=BACKENDS, required=True)
    parser.add_argument('--mode', choices=MODES, default='smoke')
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--workers', type=int, default=6)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers 必须 >= 1')
    directory = args.out or run_dir(args.backend)
    try:
        failures = execute(args.backend, args.mode, directory, args.resume, workers=args.workers)
    except BlockingIOError as exc:
        raise SystemExit(str(exc)) from None
    if failures:
        raise SystemExit('传输失败的阶段已单独记录，请用 --resume 续跑')


if __name__ == '__main__':
    main()
