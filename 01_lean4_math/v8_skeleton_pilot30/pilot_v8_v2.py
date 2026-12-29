"""Offline by default. Only --live enables the v7 text transport."""
from pathlib import Path
import re
import sys
import textwrap

import prepare_pilot

ROOT = Path(__file__).resolve().parent
REF = ROOT/'_v7_min'
OUT = ROOT/'run'
ARM = 'T8_skeleton_pull_v2'
prepare_pilot.REF = REF/'run'
sys.path.insert(0, str(REF))
import core

# Redirect all v7 host writes before importing its modules. Archive is input only.
core.ROOT = ROOT
core.WORK, core.DATA, core.AUDIT = ROOT/'empty_cwd', ROOT/'host', ROOT/'audit'
import pilot as t6
import verifier as v
import transport
from core import read, require, sha, fhash, pin

HOLE = re.compile(r'\bsorry\b')
FALLBACK = re.compile(r'\bfirst\b[\s\S]*?\|[\s\S]*?\bsorry\b')


def cohort():
    require(fhash(prepare_pilot.LOCK) == '298338bb93413351e138a59c74ee9885df4a9961fa77316d26ca40d3b4e63cc5', 'lock drift')
    ids = prepare_pilot.locked()
    pool = prepare_pilot.pool()
    require(read(prepare_pilot.REF/'plan.json')['params'] == t6.PARAM, 'model drift')
    for pid in ids:
        base = prepare_pilot.REF/pid
        snap = read(base/'prefix/snapshot.json')
        require(not snap['solved'], 'solved prefix')
        v.check_target(pool[pid])
        yield pool[pid], snap, t6.history(base, snap)


def clean(s):
    out = []
    i = depth = 0
    while i < len(s):
        if s.startswith('/-', i):
            depth += 1
            out.append(' ')
            i += 2
        elif depth and s.startswith('-/', i):
            depth -= 1
            i += 2
        elif not depth and s.startswith('--', i):
            i = s.find('\n', i)
            if i < 0:
                break
        else:
            if not depth or s[i] == '\n':
                out.append(s[i])
            i += 1
    require(depth == 0, 'unclosed comment')
    return textwrap.dedent('\n'.join(x.rstrip() for x in ''.join(out).splitlines())).strip('\n')


def conclusion(state):
    return re.sub(r'[\s()]', '', state.split('⊢', 1)[1])


def direct(result):
    return sorted('L'+n[8:] for n in result['proofs'][-1]['constants'])


def skeleton(worker, q, body, visible):
    """One independently checkable hole. Probe jobs can never return ok=true."""
    try:
        body = clean(body)
        if FALLBACK.search(body):
            return None, 'fallback'
        if len(HOLE.findall(body)) != 1:
            return None, 'hole_count'
        if t6.suspicious(body):
            return None, 'shield'
        # Only substitute a trusted tactic after v7 has validated all other code.
        marker = 'pilotHoleMarker'
        require(marker not in body, 'reserved marker')
        job = v.prepare(q, HOLE.sub(marker, body), visible)
        item = job['items'][-1]
        require(item['body'].count(marker) == 1, 'marker collision')
        probe = ('(focus (first | (change (' + q['goal'] +
                 '); trace "DTR_ZERO"; sorry) | (trace_state; sorry)))')
        item['body'] = '  trace_state\n' + item['body'].replace(marker, probe)
        logs = worker.raw(dict(job, mode='probe')).get('probe', [])
        if len(logs) == 2 and any(x.strip() == 'DTR_ZERO' for x in logs):
            return None, 'zero'
        if len(logs) != 2 or '⊢' not in logs[0]:
            return None, 'invalid'
        state = clean(logs[1])
        if state.count('⊢') != 1 or '…' in state:
            return None, 'invalid'
        if conclusion(logs[0]) == conclusion(state) or conclusion(state) == re.sub(r'[\s()]', '', q['goal']):
            return None, 'zero'
        if t6.suspicious(state) or len(state) > 4000:
            return None, 'shield'
        return dict(code=body, target=state), 'valid'
    except ValueError:
        return None, 'invalid'


def fills(worker, q, sk, fid, visible):
    """Return a witness tactic only if the new constant survives elaboration."""
    if fid not in visible or fid in sk['code'] or not v.REF.fullmatch(fid):
        return None
    strategies = [
        ('exact', f'exact {fid}'),
        ('by_exact', f'exact (by exact {fid})'),
        ('apply', f'apply {fid}'),
        ('apply_assumption', f'(apply {fid} <;> assumption)'),
        ('simpa', f'simpa using {fid}'),
        ('elim', f'solve_by_elim only [{fid}, *]'),
    ]
    for n in range(1, 5):
        args = ' '.join(['_'] * n)
        strategies.extend([
            (f'refine_{n}', f"(refine' {fid} {args} <;> assumption)"),
            (f'simpa_{n}', f'simpa using ({fid} {args})'),
            (f'assumption_{n}', f'exact {fid} ' + ' '.join(['(by assumption)'] * n)),
        ])
    for method, tactic in strategies:
        result = worker.verify(q, HOLE.sub(tactic, sk['code']), visible)
        if result['ok'] and fid in direct(result):
            return method
    return None


def continued(code, proof):
    def tokens(s):
        return re.findall(r"[\w']+|[^\s]", s)
    fixed = [tokens(x) for x in HOLE.split(code) if x.strip()]
    proof = clean(proof)
    seq = tokens(proof)
    start = 0
    strict = bool(fixed)
    for chunk in fixed:
        for j in range(start, len(seq)-len(chunk)+1):
            if seq[j:j+len(chunk)] == chunk:
                start = j + len(chunk)
                break
        else:
            strict = False
            break

    def declarations(s):
        return {tuple(tokens(m)) for m in re.findall(
            r"\b(?:have|suffices)\s+(?:[\w']+\s*)?:\s*([^\n]+?)(?=:=|\bby\b|$)", s, re.M)}
    return strict, strict or len(declarations(code) & declarations(proof)) >= 2


def request(q, r, seat, prev, snap, r2, candidates):
    data, vis, pub, me, prior = t6.request_data(q, t6.FACT_ONLY, r, seat, prev, snap, r2)
    eligible = [sk for sk in candidates if sk['seat'] != seat and
                all(m[0] in vis for m in v.REF.finditer(sk['code']+'\n'+sk['target']))]
    sk = eligible[(seat-1) % len(eligible)] if eligible else None
    if sk:
        data['prompt'] += (
            '\n\nOptional partial proof from a peer. Supply a verified FACT for the hole, '
            'quantifying local assumptions. Complete the original PROOF without placeholders.\n'
            + clean(sk['code']) + '\nHole context and goal\n' + clean(sk['target']))
    if r in (3, 4):
        data['prompt'] += (
            '\n\nException to No sorry: if you cannot complete the original PROOF, you may leave '
            'at most one sorry in a strictly simpler intermediate have or suffices subgoal '
            '(never on the original goal or as a first ... | sorry fallback), but only complete '
            'PROOF and FACT entries with zero sorry pass.')
    return data, vis, pub, me, prior, sk
