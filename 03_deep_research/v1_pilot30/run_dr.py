"""Run isolated two-stage searches. Only the scorer needs reference answers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import json
import threading
import time

from bm25 import BM25
from dr_common import (ARMS, MODES, ROOT, atomic, frozen, identity, load, run_dir,
                       sealed, valid)
from env_dr import (INPUT, RAW_INPUT, OUTPUT, ROUNDS, SECONDS, Stage, output_used,
                    rules, violations, within_limits)
from handoff import extract, successful
from transport_dr import BACKENDS, TransportError, estimate


def positive(value):
    n = int(value)
    if n < 1:
        raise argparse.ArgumentTypeError('必须为正整数')
    return n


def visible(turns):
    return [dict(text=t['text'], result=t['result']) for t in turns]


def context(question, arm, senior, transfer):
    data = dict(question=question, current=[])
    if arm == 'DR_keep':
        # Keep failed turns in the audit log and in-stage feedback only.
        executed = (turn for turn in senior['turns'] if successful(turn))
        data['previous'] = dict(question=question, current=visible(executed))
    if arm in ('DR_both', 'DR_evidence_only'):
        data['evidence'] = transfer['evidence']
    if arm in ('DR_both', 'DR_guess_only'):
        data['guess'] = transfer['guess']
    data['rules'] = rules(arm, bool(data.get('evidence')))
    return data


class Stopped(Exception):
    pass


def phase(backend, question, arm, index, stop, senior=None, transfer=None):
    data = context(question, arm, senior, transfer)
    stage = Stage(question, index, data.get('evidence', ()), data.get('previous', {}).get('current'))
    turns = []
    used = dict(prompt_tokens=0, experiment_input_tokens=0, completion_tokens=0, reasoning_tokens=0)
    started = time.monotonic()
    status = 'round_limit'
    for _ in range(ROUNDS):
        if stop.is_set():
            raise Stopped()
        remaining = OUTPUT - output_used(used)
        if remaining <= 0:
            status = 'output_limit'
            break
        if used['prompt_tokens'] >= RAW_INPUT:
            status = 'raw_input_limit'
            break
        data['current'] = visible(turns)
        data['remaining'] = stage.remaining()
        data['remaining_output_tokens_including_reasoning'] = remaining
        prompt = json.dumps(data, ensure_ascii=False, separators=(',', ':'))
        cost = estimate(prompt)
        if used['experiment_input_tokens'] + cost > INPUT:
            status = 'input_limit'
            break
        left = SECONDS - (time.monotonic() - started)
        if left <= 0:
            status = 'timeout'
            break
        used['experiment_input_tokens'] += cost
        try:
            reply = BACKENDS[backend](prompt, remaining, left)
        except TimeoutError:
            status = 'timeout'
            break
        if stop.is_set():
            raise Stopped()
        for key in ('prompt_tokens', 'completion_tokens', 'reasoning_tokens'):
            used[key] += reply['usage'][key]
        reply['usage']['experiment_input_tokens'] = cost
        if used['prompt_tokens'] > RAW_INPUT:
            status = 'raw_input_limit'
        elif output_used(used) > OUTPUT:
            status = 'output_limit'
        elif time.monotonic() - started > SECONDS:
            status = 'timeout'
        else:
            result = stage.step(reply['text'])
            turns.append(dict(reply, result=result))
            if stage.submission:
                status = 'submitted'
                break
            continue
        # An over-budget response is charged but never executed.
        turns.append(dict(reply, result=stage.step(reply['text'], blocked=status)))
        break
    record = dict(arm=arm, turns=turns, reads=stage.current_reads,
                  counts=stage.counts(), usage=used, elapsed=time.monotonic() - started,
                  status=status, violations=violations(turns),
                  soft_limit_hits=sum(t['result'].get('soft_limit', False) for t in turns),
                  answer=(stage.submission or {}).get('answer', ''))
    record['compliant'] = status == 'submitted' and not record['violations'] and within_limits(record)
    return record


def read_cache(path):
    try:
        return load(path)
    except (FileNotFoundError, ValueError, RecursionError):
        return None


def run_question(row, directory, freeze, backend, mode, index, stop, resume):
    base = directory / row['qid']

    def execute(arm, senior=None, transfer=None):
        parent = senior['sha256'] if senior else None
        expected = identity(freeze, backend, mode, row, arm, parent)
        path = base / (arm + '.json')
        if resume:
            old = read_cache(path)
            if valid(old, expected):
                return old
        result = phase(backend, row['question'], arm, index, stop, senior, transfer)
        record = sealed(dict(result, identity=expected, complete=True, arm=arm,
                             qid=row['qid'], parent=parent))
        atomic(path, record)
        frozen_result = load(path)
        if not valid(frozen_result, expected):
            raise ValueError('阶段记录校验失败')
        return frozen_result

    senior = execute('senior')
    transfer = extract(senior, index.docs)
    reason = None
    if transfer['zero_evidence']:
        reason = 'ZERO_EVIDENCE_STOP'
    elif not transfer['verification']['ok']:
        reason = 'EVIDENCE_VERIFICATION_STOP'
    if reason:
        stop.set()
    path = base / 'handoff.json'
    record = sealed(dict(transfer, parent=senior['sha256'], stop=reason))
    if not resume or read_cache(path) != record:
        atomic(path, record)
    if reason:
        print(reason, row['qid'], flush=True)
        raise Stopped()
    for arm in ARMS:
        if stop.is_set():
            raise Stopped()
        execute(arm, senior, transfer)
    print('DONE', row['qid'], len(ARMS), flush=True)


def run(args):
    rows, freeze = frozen(args.mode)
    rows = rows[:args.limit]
    root = run_dir(args.backend)
    root.mkdir(exist_ok=True)
    directory = root / args.mode
    with (root / '.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit('该后端已有任务在运行') from None
        plan = directory / 'plan.json'
        if directory.exists() and not args.resume and any(directory.iterdir()):
            raise SystemExit('已有记录，请使用 --resume 续跑')
        selected = [r['qid'] for r in rows]
        if args.resume and plan.exists():
            previous = load(plan)
            if previous['freeze'] == freeze and len(previous['qids']) > len(selected):
                selected = previous['qids']
        atomic(plan, dict(freeze=freeze, qids=selected))
        index = BM25(load(ROOT / 'pool/corpus.json'))
        stop = threading.Event()

        def worker(row):
            if stop.is_set():
                return
            try:
                run_question(row, directory, freeze, args.backend, args.mode,
                             index, stop, args.resume)
            except BaseException:
                stop.set()
                raise

        workers = args.workers or (2 if args.backend == 'ds' else 1)
        with ThreadPoolExecutor(max_workers=min(workers, len(rows))) as executor:
            futures = [executor.submit(worker, row) for row in rows]
            for future in futures:
                future.result()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--backend', choices=BACKENDS, required=True)
    parser.add_argument('--mode', choices=MODES, required=True)
    parser.add_argument('--limit', type=positive)
    parser.add_argument('--workers', type=positive)
    parser.add_argument('--live', action='store_true')
    parser.add_argument('--resume', action='store_true')
    args = parser.parse_args()
    if args.backend != 'mock' and not args.live:
        parser.error('真实后端需要显式指定 --live')
    try:
        run(args)
    except Stopped:
        raise SystemExit(1) from None
    except TransportError as error:
        raise SystemExit(str(error)) from None


if __name__ == '__main__':
    main()
