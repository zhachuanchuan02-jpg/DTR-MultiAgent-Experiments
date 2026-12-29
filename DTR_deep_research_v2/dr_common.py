"""File formats shared by preparation, execution and scoring."""
import hashlib
import json
import os
from pathlib import Path
import tempfile

ROOT = Path(__file__).resolve().parent
MODES = {'smoke': 'smoke10', 'main': 'main50'}
ARMS = ('DR_keep', 'DR_none', 'DR_evidence_only', 'DR_guess_only', 'DR_both')
SCRIPTS = ('bm25.py', 'dr_common.py', 'build_pool.py', 'env_dr.py',
           'handoff.py', 'transport_dr.py', 'run_dr.py', 'eval_dr.py',
           'report_dr.py', 'test_dr_offline.py')


def load(path):
    return json.loads(Path(path).read_text(encoding='utf-8'))


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def fingerprint(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True, ensure_ascii=False,
                                     allow_nan=False).encode()).hexdigest()


def atomic(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not isinstance(data, str):
        data = json.dumps(data, indent=2, ensure_ascii=False, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile('w', dir=path.parent, suffix='.tmp',
                                     encoding='utf-8', delete=False) as f:
        tmp = Path(f.name)
        try:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def frozen(mode, scoring=False):
    path = ROOT / 'pool/manifest.json'
    manifest = load(path)
    name = MODES[mode]
    pool = 'pool/pool_' + name + '.json'
    files = [pool, *SCRIPTS]
    if scoring:
        files.append('gold/gold_' + name + '.json')
    if manifest['leaks'] != 0 or any(digest(ROOT / f) != manifest['sha256'][f]
                                     for f in files):
        raise ValueError('冻结文件校验失败')
    return load(ROOT / pool), digest(path)


def run_dir(backend):
    return ROOT / ('run_' + backend)


def identity(freeze, backend, mode, question, arm, parent):
    return fingerprint([freeze, backend, mode, question, arm, parent])


def sealed(record):
    return dict(record, sha256=fingerprint(record))


def intact(record, expected):
    return (isinstance(record, dict) and record.get('identity') == expected
            and record.get('sha256') == fingerprint(
                {k: v for k, v in record.items() if k != 'sha256'}))


def valid(record, expected):
    return (intact(record, expected) and record.get('complete') is True
            and record.get('status') in ('submitted', 'not_submitted',
                                         'invalid_note', 'budget_exhausted'))


def failed_record(record, expected):
    return (intact(record, expected) and record.get('complete') is False
            and record.get('status') == 'transport_failed')
