"""Shared grading and storage. Public runs never use the private reference."""
import hashlib
import json
import subprocess
import tempfile
from contextlib import contextmanager
from pathlib import Path
from common import ROOT, unpack, candidate_patch, guard, pytest

RUN = ROOT / 'run'
ARMS = ('C_none', 'C_loose', 'C_strict')
ALL = ('senior', *ARMS)
REPRO = 'repro_test.py'


def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()


def sources(w):
    files = [*(w/'tests').rglob('*.py'), w/REPRO, w/'conftest.py']
    return {str(p.relative_to(w)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in files if p.is_file() and not p.is_symlink()}


def expected(ref):
    return {n: v for n, v in ref.items() if v == 'passed'}


def exact_pass(r, ref):
    return bool(expected(ref) and r['rc'] == 0 and r.get('nodes') == expected(ref)
                and r.get('collected') == sorted(ref) and r.get('intact') is True)


def verified(r):
    nodes = r.get('nodes', {})
    failed = {n for n, v in nodes.items() if v == 'failed'}
    return bool(r['rc'] == 1 and r.get('intact') and failed and r['out'].strip()
                and r.get('collected') == sorted(nodes)
                and all(n.startswith(REPRO+'::') and v in ('passed','failed')
                        for n,v in nodes.items())
                and failed == set(r.get('assertions', [])))


class BadPatch(Exception):
    pass


@contextmanager
def workspace(t, diff=''):
    guard(32_000_000)
    parent = ROOT/'ladder_work'
    parent.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        w = Path(tmp)
        unpack(t, w)
        before = sources(w)
        try:
            candidate_patch(w, diff)
        except (ValueError, subprocess.CalledProcessError) as error:
            raise BadPatch from error
        if before != sources(w):
            raise BadPatch
        yield w


def checked(w, args, ref=None, timeout=15):
    before = sources(w)
    excluded = [n for n,v in (ref or {}).items() if v != 'passed']
    r = pytest(w, args, secure=True, exclude=excluded, timeout=timeout)
    if r['rc'] == -6 or any(x in r['out'] for x in ('sandbox_apply:', 'sandbox-exec:')):
        raise RuntimeError('Seatbelt unavailable')
    r['intact'] = before == sources(w)
    return r


def trial(t, diff='', code='', ref=None, timeout=15):
    with workspace(t, diff) as w:
        if code:
            (w/REPRO).write_text(code)
        return checked(w, [REPRO] if code else t['visible'], ref, timeout)
