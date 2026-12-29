"""Offline acceptance on the frozen artifacts and simulated backends only."""
from collections import Counter, defaultdict
import fcntl
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch, Mock

from bm25 import BM25
from build_pool import RAW, select
from dr_common import ARMS, MODES, ROOT, SCRIPTS, digest, load
from env_dr import Stage, PHASE1, PHASE2, INPUT, RAW_INPUT, OUTPUT
from eval_dr import normalize, score, exact, evaluate, summarize, ROLES
from handoff import (check_reasoning_note, candidate, verify_evidence, evidence_from,
                     guess_from, package)
from report_dr import GATES
from run_dr import execute
import transport_dr as tr

NOTE = 'The two clues point to the same city. The date still needs verification.'
TEXT = 'one two three four five six seven eight nine ten eleven twelve extra words here beyond'
QUESTION = dict(question='Which city?', docs=[
    dict(doc_id='D%02d' % i, text=TEXT + ' city %d' % i) for i in range(1, 21)])
SUBMIT = dict(action='submit', answer='Paris', reasoning_note=NOTE)


def reply(action, raw=30, output=8, thinking=2):
    return dict(text=json.dumps(action), usage=dict(prompt_tokens=raw, completion_tokens=output,
                                                    reasoning_tokens=thinking), seconds=0)


def scripted(stage, actions):
    with patch.dict(tr.BACKENDS, mock=Mock(side_effect=[reply(a) for a in actions])):
        return stage.run('mock')


class Pool(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = load(ROOT / 'pool/manifest.json')
        cls.pool, cls.gold = [], []
        for name in MODES.values():
            cls.pool.extend(load(ROOT / ('pool/pool_' + name + '.json')))
            cls.gold.extend(load(ROOT / ('gold/gold_' + name + '.json')))
        sources = defaultdict(list)
        questions = {q['question'] for q in cls.pool}
        with (ROOT / RAW).open(encoding='utf-8') as f:
            for row in map(json.loads, f):
                if row['question'] in questions:
                    sources[row['question']].append(row)
        cls.entries = []
        for q, g in zip(cls.pool, cls.gold):
            corpus = {d['text']: d['doc_id'] for d in q['docs']}
            row, = [x for x in sources[q['question']] if
                    {p['paragraph_text'] for p in x['paragraphs']} == set(corpus)]
            steps = row['question_decomposition']
            idx = {p['idx']: corpus[p['paragraph_text']] for p in row['paragraphs']}
            supports = [idx[s['paragraph_support_idx']] for s in steps]
            cls.entries.append((q, g, row, BM25(q['docs']), supports))

    def test_freeze(self):
        hashes = self.manifest['sha256']
        files = {RAW, *SCRIPTS}
        for name, size in zip(MODES.values(), (10, 50)):
            for folder in ('gold', 'pool'):
                path = '%s/%s_%s.json' % (folder, folder, name)
                files.add(path)
                self.assertEqual(len(load(ROOT / path)), size)
        self.assertEqual(set(hashes), files)
        for path, sha in hashes.items():
            self.assertEqual(sha, digest(ROOT / path))

    def test_long_history_final_reserve(self):
        def exercise(prompt, remaining, timeout):
            data = json.loads(prompt)
            turns = data['current']
            if data['turn'] == 'final':
                action = SUBMIT
            elif len(turns) % 2:
                hit = turns[-1]['result']['hits'][(len(turns)//2) % 5]
                action = dict(action='read_doc', doc_id=hit['doc_id'])
            else:
                action = dict(action='search', query=data['question'])
            return reply(action)

        with patch.dict(tr.BACKENDS, mock=exercise):
            for q in self.pool:
                senior = Stage(q).run('mock')
                stage = Stage(q, 'DR_keep', senior)
                previous = json.loads(stage.prompt('normal'))['previous']
                self.assertEqual(previous, [dict(text=t['text'], result=t['result'])
                                            for t in senior['current']])
                result = stage.run('mock')
                self.assertTrue(result['final_used'], q['qid'])
                self.assertEqual(result['status'], 'submitted', q['qid'])
                self.assertGreaterEqual(result['remaining']['input'], 0)

    def test_seeded_selection(self):
        pool, gold, _ = select()
        self.assertEqual(pool, self.pool)
        self.assertEqual(gold, self.gold)
        self.assertEqual(self.manifest['seed'], 42)
        self.assertTrue(all(q['hop'] == 4 for q in self.pool[:10]))

    def test_separation_and_source(self):
        self.assertEqual(len(self.entries), 60)
        self.assertEqual(len({q['qid'] for q in self.pool}), 60)
        for q, g, row, index, ids in self.entries:
            self.assertEqual(set(q), {'qid', 'question', 'hop', 'docs'})
            self.assertEqual(set(g), {'qid', 'hop', 'answer', 'answer_aliases',
                                      'support_doc_ids', 'final_support_doc_id'})
            self.assertEqual(g['qid'], q['qid'])
            self.assertTrue(row['answerable'])
            self.assertEqual(len(row['paragraphs']), 20)
            self.assertEqual(len(set(d['text'] for d in q['docs'])), 20)
            self.assertEqual(list(index.docs), ['D%02d' % n for n in range(1, 21)])
            self.assertTrue(all(set(d) == {'doc_id', 'text'} for d in q['docs']))
            self.assertIn(q['hop'], (3, 4))
            self.assertEqual(g['hop'], q['hop'])
            self.assertEqual(len(set(ids)), q['hop'])
            self.assertTrue(row['id'].startswith(str(q['hop']) + 'hop'))
            self.assertEqual(g['support_doc_ids'], ids)
            self.assertEqual(g['final_support_doc_id'], ids[-1])
            for field in ('answer', 'answer_aliases'):
                self.assertEqual(g[field], row[field])

    def test_double_unique(self):
        answers = {normalize(g['answer']) for g in self.gold}
        finals = {index.docs[ids[-1]]['text'] for _, _, _, index, ids in self.entries}
        self.assertEqual((len(answers), len(finals)), (60, 60))
        self.assertEqual(self.manifest['unique_answers'], len(answers))
        self.assertEqual(self.manifest['unique_final_docs'], len(finals))

    def test_leaks(self):
        for q, g, _, index, ids in self.entries:
            hits = [h['doc_id'] for h in index.search(q['question'], 5)]
            texts = [q['question']] + [d['text'] for d in q['docs']
                                       if d['doc_id'] != ids[-1]]
            self.assertEqual(len(texts), 20)
            texts.extend(index.docs[i]['text'] for i in hits)
            for text in texts:
                normalized = normalize(text)
                for answer in [g['answer']] + g['answer_aliases']:
                    self.assertNotRegex(text.lower(), r'(?<!\w)' + re.escape(answer.lower()) + r'(?!\w)')
                    self.assertNotIn(' ' + normalize(answer) + ' ', ' ' + normalized + ' ')
        self.assertEqual(self.manifest['leaks'], 0)

    def test_all_hops(self):
        checks = 0
        for q, g, row, index, ids in self.entries:
            steps = row['question_decomposition']
            for k, step in enumerate(steps):
                refs = re.findall(r'#(\d+)', step['question'])
                self.assertEqual(refs, [str(k)] if k else [])
                query = re.sub(r'#\d+', '', step['question']) + ' ' + ' '.join(
                    steps[int(i)-1]['answer'] for i in refs)
                top = [h['doc_id'] for h in index.search(query, 5) if h['score'] > 0]
                self.assertIn(ids[k], top, q['qid'])
                checks += 1
        self.assertEqual(checks, sum(q['hop'] for q in self.pool))
        self.assertEqual(self.manifest['oracle_hop_top5'], '60/60')
        print('ORACLE 60/60, %d/%d hops' % (checks, checks), flush=True)


class Grading(unittest.TestCase):
    def test_clock(self):
        for expected, variants in [('05:00', ['5am','5 a.m.','5:00 AM']),
                                   ('13:30', ['1:30pm', '1:30 p.m.']),
                                   ('00:00', ['12 a.m.']), ('12:00', ['12 p.m.'])]:
            for form in variants:
                self.assertEqual(normalize(form), normalize(expected))

    def test_dates_numbers(self):
        self.assertEqual(normalize('(1783)'), '1783')
        self.assertEqual(normalize('The Treaty of Paris (1783)'), 'treaty of paris 1783')
        self.assertEqual(normalize('7,531'), '7531')
        self.assertNotEqual(normalize('7,53'), '753')
        self.assertEqual(normalize('-7,531.40 kg'), '-7531.40 kg')
        self.assertEqual(normalize('−0.25'), '-0.25')

    def test_alias_and_bag(self):
        gold = dict(answer='New York', answer_aliases=['New York City', 'NYC'])
        self.assertEqual(score('the NYC!', gold), (1, 1))
        self.assertEqual(score('York New', gold), (0, 1))
        self.assertEqual(score('York York', gold), (0, .5))
        self.assertEqual(score('', gold), (0, 0))

    def test_exact(self):
        self.assertEqual(exact(0, 0), 1)
        self.assertEqual(exact(6, 0), 1/32)
        self.assertEqual(exact(1, 5), 14/64)
        self.assertEqual(exact(5, 1), exact(1, 5))

    def test_statistics_and_gates(self):
        counts = {a: Counter(submitted=10) for a in ROLES}
        rows = []
        for i in range(10):
            row = {a: dict(em=int(i >= 2), answer='paris') for a in ROLES}
            if i < 4:
                row['DR_evidence_only'] = dict(em=int(i < 2), answer='rome')
            rows.append(row)
        s = summarize(rows, counts, 0, 1)
        self.assertTrue(s['gate1'] and s['gate2'])
        self.assertEqual((s['disagree'], s['rescued']), (4, 2))
        self.assertEqual(counts['DR_both']['copied'], 2)
        self.assertEqual(counts['DR_evidence_only']['spoiled'], 2)
        self.assertEqual(counts['DR_evidence_only']['rescued'], 2)
        self.assertEqual(len(s['pairs']), 4)


class Handoff(unittest.TestCase):
    def test_note(self):
        for bad in ['', 'Too short.', NOTE + ' D05.', NOTE + ' d19.',
                    'A single sentence with enough characters.', 'Hi. ' * 5, 'x' * 1201 + NOTE]:
            self.assertFalse(check_reasoning_note(bad, QUESTION['docs']))
        self.assertTrue(check_reasoning_note(NOTE, QUESTION['docs']))

    def test_short_answers(self):
        self.assertEqual(candidate('D05 "Warner Bros. Records"'), 'Warner Bros. Records')
        self.assertEqual(candidate('around 140 million years ago'), 'around 140 million years ago')
        self.assertEqual(candidate('-12.25 kg'), '-12.25 kg')
        self.assertEqual(candidate('D01'), '')

    def test_twelve_words(self):
        excerpt = ', '.join(TEXT.upper().split()[:12])
        self.assertFalse(check_reasoning_note('It says ' + excerpt + '. I agree.', QUESTION['docs']))
        self.assertTrue(check_reasoning_note('It says ' + excerpt[:-8] + '. I agree.', QUESTION['docs']))

    def test_rewrite_only(self):
        result = scripted(Stage(QUESTION), [dict(action='submit', answer='Paris'),
                          dict(answer='Rome', reasoning_note=NOTE), dict(reasoning_note=NOTE)])
        self.assertEqual(result['answer'], 'Paris')
        self.assertEqual(result['reasoning_note'], NOTE)
        self.assertEqual(result['rewrites'], 2)
        self.assertEqual(result['remaining']['rounds'], 7)
        self.assertEqual(result['status'], 'submitted')

    def test_invalid_after_two(self):
        result = scripted(Stage(QUESTION), [dict(SUBMIT, reasoning_note=''), {}, {}])
        self.assertEqual(result['status'], 'invalid_note')
        self.assertEqual(result['answer'], 'Paris')
        self.assertEqual(guess_from(result, QUESTION['docs']), {})
        self.assertEqual(candidate('"D05 Paris". Another sentence.'), 'Paris')
        self.assertEqual(candidate(TEXT), '')

    def test_exact_quotes_and_isolation(self):
        senior = scripted(Stage(QUESTION), [dict(action='search', query='city'),
                          dict(action='read_doc', doc_id='D02'),
                          dict(action='read_doc', doc_id='D01'), SUBMIT])
        docs = QUESTION['docs']
        items = evidence_from(senior['current'], docs)
        self.assertEqual([i['doc_id'] for i in items], ['D02','D01'])
        self.assertTrue(verify_evidence(items, docs))
        for bad in [dict(items[0], extra=''), dict(items[0], quote=items[0]['quote'] + ' '),
                    dict(items[0], quote=1), dict(items[0], doc_id='D03')]:
            self.assertFalse(verify_evidence([bad], docs))
        for arm, keys in zip(ARMS, [{'previous'}, set(), {'evidence'}, {'guess'}, {'guess','evidence'}]):
            visible = package(arm, senior, docs)
            self.assertEqual(set(visible), keys)
            if 'guess' in visible:
                self.assertEqual(visible['guess'], dict(candidate_answer='Paris', reasoning_note=NOTE))
            if 'previous' in visible:
                self.assertEqual(visible['previous'], senior['current'])
            stage = Stage(QUESTION, arm, senior)
            self.assertEqual('text' in stage.read_doc('D02'), arm in (ARMS[0], ARMS[2], ARMS[4]))
            self.assertIn('error', stage.read_doc('D03'))


class Environment(unittest.TestCase):
    def test_search_read(self):
        stage = Stage(QUESTION)
        self.assertIn('error', stage.read_doc('D01'))
        hits = stage.search('city')['hits']
        self.assertEqual(len(hits), 5)
        self.assertEqual(set(hits[0]), {'doc_id','preview','score'})
        self.assertEqual(hits[0]['preview'], ' '.join(TEXT.split()[:15]))
        self.assertIn('error', stage.read_doc('D20'))
        self.assertEqual(stage.read_doc('D01')['text'], TEXT + ' city 1')
        self.assertEqual(estimate_remaining(stage), (3, 3))

    def test_instant_submit(self):
        for stage in (Stage(QUESTION), Stage(QUESTION, 'DR_none', {})):
            self.assertEqual(scripted(stage, [SUBMIT])['status'], 'submitted')

    def test_final_turn(self):
        for stage, limits in [(Stage(QUESTION), PHASE1), (Stage(QUESTION, 'DR_none', {}), PHASE2)]:
            actions = [dict(action='search', query='city'),
                       dict(action='read_doc', doc_id='D01')] * limits['search']
            prompts = []
            def backend(prompt, remaining, timeout):
                prompts.append(json.loads(prompt))
                return reply((actions + [SUBMIT])[len(prompts)-1])
            with patch.dict(tr.BACKENDS, mock=backend):
                result = stage.run('mock')
            self.assertEqual(result['status'], 'submitted')
            self.assertEqual(len(prompts), limits['rounds'] + 1)
            self.assertTrue(result['final_used'])
            self.assertIn('must submit', prompts[-1]['instructions'])
            for p in prompts:
                self.assertIn('Return EXACTLY ONE JSON object per turn', p['instructions'])
                self.assertIn('remaining', p)
            self.assertEqual(estimate_remaining(stage), (0, 0))

    def test_soft_limit_and_final_restriction(self):
        r = scripted(Stage(QUESTION), [dict(action='search', query='city')]*9)
        self.assertEqual(r['status'], 'not_submitted')
        self.assertIn('limit', r['current'][4]['result']['error'])
        self.assertEqual(r['current'][-1]['turn'], 'final')
        self.assertEqual(len(r['current']), 9)

    def test_token_accounting(self):
        stage = Stage(QUESTION)
        cost = tr.estimate(stage.prompt('normal'))
        r = scripted(stage, [SUBMIT])
        self.assertEqual(r['remaining']['input'], INPUT-cost)
        self.assertEqual(r['remaining']['raw_input'], RAW_INPUT-30)
        self.assertEqual(r['remaining']['output'], OUTPUT-10)
        for key, value in [('output', 9), ('input', 10), ('raw_input', 10)]:
            stage = Stage(QUESTION)
            stage.remaining[key] = value
            self.assertEqual(scripted(stage, [SUBMIT])['status'], 'budget_exhausted')

    def test_output_overrun_and_exact_fit(self):
        stage = Stage(QUESTION)
        stage.remaining['output'] = 9
        response = reply(SUBMIT, output=17, thinking=3)
        with patch.dict(tr.BACKENDS, mock=Mock(return_value=response)):
            record = stage.run('mock')
        self.assertEqual(record['remaining']['output'], 0)
        self.assertEqual(record['status'], 'budget_exhausted')
        self.assertEqual(record['answer'], '')
        turn, = record['current']
        self.assertEqual(turn['usage'], response['usage'])
        self.assertEqual(turn['result']['output_overrun'], 11)
        stage = Stage(QUESTION)
        stage.remaining['output'] = 10
        record = scripted(stage, [SUBMIT])
        self.assertEqual(record['remaining']['output'], 0)
        self.assertEqual(record['status'], 'submitted')


def estimate_remaining(stage):
    return stage.remaining['search'], stage.remaining['read']


class Transport(unittest.TestCase):
    @patch('transport_dr.time.sleep')
    def test_retries(self, sleep):
        backend = Mock(side_effect=[TimeoutError(), ConnectionResetError(), reply(SUBMIT)])
        with patch.dict(tr.BACKENDS, mock=backend):
            r = Stage(QUESTION).run('mock')
        self.assertEqual(backend.call_count, 3)
        self.assertTrue(all(c == backend.call_args for c in backend.call_args_list))
        self.assertEqual(backend.call_args.args[-1], 300)
        self.assertEqual(r['remaining']['rounds'], 7)
        self.assertEqual(r['remaining']['output'], OUTPUT-10)
        self.assertEqual(r['current'][0]['retries'], 2)

    @patch('transport_dr.time.sleep')
    @patch('transport_dr.http.client.HTTPSConnection')
    def test_http(self, connection, sleep):
        response = connection.return_value.getresponse.return_value
        response.read.return_value = b'{}'
        with patch.dict(os.environ, DS_API_KEY='synthetic-only-value', DS_API_BASE='https://example.invalid',
                        DS_MODEL=tr.DS_MODEL):
            for status in (408, 429, 501, 599, 403):
                connection.reset_mock()
                response.status = status
                with self.assertRaises(tr.TransportError):
                    tr.request('ds', 'question', 100)
                self.assertEqual(connection.call_count, 1 if status == 403 else 3)
            body = json.loads(connection.return_value.request.call_args.args[2])
            self.assertEqual(body['model'], 'deepseek/deepseek-v4.1-flash-1214')
            self.assertEqual(body['temperature'], .2)
            self.assertEqual(body['thinking'], {'type':'disabled'})

    def test_three_layers(self):
        marker = 'synthetic-only-value'
        with patch.dict(os.environ, DS_API_KEY=marker):
            for text in [marker, json.dumps(dict(extra=marker)).replace('synth', r'\u0073ynth'),
                         json.dumps(dict(text=json.dumps(dict(answer=marker)).replace(
                             'synth', r'\u0073ynth')))]:
                with self.assertRaises(tr.TransportError) as exc:
                    tr.parse_codex(text, 'question', time.monotonic())
                self.assertNotIn(marker, str(exc.exception))
                self.assertIn('敏感', str(exc.exception))

    def test_reconnect_vs_failure(self):
        stream = '\n'.join(map(json.dumps, [
            dict(type='error', message='reconnecting'),
            dict(type='item.completed', item=dict(type='agent_message', text='ok')),
            dict(type='turn.completed', usage=dict(input_tokens=10, output_tokens=2,
                                                   reasoning_output_tokens=1))]))
        self.assertEqual(tr.parse_codex(stream, '', time.monotonic())['text'], 'ok')
        with self.assertRaises(tr.TransportError):
            tr.parse_codex('{"type":"turn.failed"}', '', time.monotonic())
        with self.assertRaises(tr.TransportError):
            tr.parse_codex('{"type":"item.started","item":{"type":"web_search"}}', '', time.monotonic())

    @patch('transport_dr.weekly_percent', return_value=10)
    @patch('transport_dr.time.sleep')
    @patch('transport_dr.subprocess.run')
    def test_failed_turn_overrides_reconnect(self, run, sleep, quota):
        stream = '{"type":"error","message":"EOF"}\n{"type":"turn.failed"}\n'
        run.return_value = subprocess.CompletedProcess([], 1, stream, 'Reconnecting... 1/5')
        with self.assertRaises(tr.TransportError):
            tr.request('gpt', 'question', 100)
        run.assert_called_once()
        sleep.assert_not_called()
        run.reset_mock()
        run.side_effect = subprocess.TimeoutExpired([], 300, output=stream.encode())
        with self.assertRaises(tr.TransportError):
            tr.request('gpt', 'question', 100)
        run.assert_called_once()
        sleep.assert_not_called()

    @patch('transport_dr.weekly_percent', return_value=10)
    @patch('transport_dr.time.sleep')
    @patch('transport_dr.subprocess.run')
    def test_transport_only_retries(self, run, sleep, quota):
        for stream, stderr, attempts in [
                ('', 'Reconnecting... 1/5', 3),
                ('{"type":"error","message":"unexpected EOF"}', '', 3),
                ('unexpected EOF', '', 3),
                ('{"type":"error","message":"HTTP 403"}', 'Reconnecting...', 1),
                ('{"type":"agent_message","text":"500 timeout"}', '', 1),
                ('', 'permission denied', 1)]:
            run.reset_mock()
            run.return_value = subprocess.CompletedProcess([], 1, stream, stderr)
            with self.assertRaises(tr.TransportError):
                tr.request('gpt', 'question', 100)
            self.assertEqual(run.call_count, attempts)
        for error, attempts in [(EOFError(), 3), (PermissionError(), 1)]:
            backend = Mock(side_effect=error)
            with patch.dict(tr.BACKENDS, mock=backend), self.assertRaises(tr.TransportError):
                tr.request('mock', 'question', 100)
            self.assertEqual(backend.call_count, attempts)

    @patch('transport_dr.weekly_percent', return_value=84.9)
    @patch('transport_dr.subprocess.run')
    def test_gpt_isolation(self, run, quota):
        def simulate(command, **kw):
            self.assertNotIn('--ephemeral', command)
            self.assertIn('read-only', command)
            self.assertEqual(list(Path(kw['cwd']).iterdir()), [])
            for key in ('DS_API_KEY', 'CODEX_API_KEY', 'OPENAI_API_KEY'):
                self.assertNotIn(key, kw['env'])
            raise subprocess.TimeoutExpired(command, 300)
        run.side_effect = simulate
        with self.assertRaises(TimeoutError):
            tr.gpt('question', 100, 300)
        quota.assert_called_once()

    def test_quota(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / 'example.jsonl'
            for n in [84.9, 85]:
                p.write_text(json.dumps(dict(rate_limits=dict(secondary=dict(
                    window_minutes=10080, used_percent=n)))))
                if n < 85:
                    self.assertEqual(tr.weekly_percent(Path(d)), n)
                else:
                    with self.assertRaises(tr.TransportError):
                        tr.weekly_percent(Path(d))


class Integration(unittest.TestCase):
    @patch('run_dr._run_questions', return_value=0)
    def test_directory_lock(self, run_questions):
        with tempfile.TemporaryDirectory() as tmp:
            gpt, ds = Path(tmp) / 'run_gpt', Path(tmp) / 'run_ds'
            gpt.mkdir()
            with (gpt / '.lock').open('a') as lock:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                with self.assertRaises(BlockingIOError):
                    execute('gpt', 'smoke', gpt)
                run_questions.assert_not_called()
                self.assertEqual(execute('ds', 'smoke', ds), 0)
                self.assertTrue((ds / '.lock').is_file())
            self.assertEqual(execute('gpt', 'smoke', gpt), 0)

    @patch('transport_dr.time.sleep')
    def test_failure_during_note_rewrite(self, sleep):
        stage = Stage(QUESTION)
        issues = [reply(dict(SUBMIT, reasoning_note=''))] + [TimeoutError()] * 3
        with patch.dict(tr.BACKENDS, mock=Mock(side_effect=issues)):
            failed = stage.run('mock')
        self.assertEqual(failed['status'], 'transport_failed')
        self.assertEqual(failed['answer'], 'Paris')
        self.assertEqual(failed['rewrites'], 0)
        resumed = Stage(QUESTION, prior=stage.state)
        result = scripted(resumed, [dict(reasoning_note=NOTE)])
        self.assertEqual(result['status'], 'submitted')
        self.assertEqual(result['answer'], 'Paris')
        self.assertEqual(result['rewrites'], 1)

    def test_mock_cli_and_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / 'run_mock'
            command = [sys.executable, '-B', str(ROOT / 'run_dr.py'), '--backend', 'mock',
                       '--mode', 'smoke', '--out', str(directory)]
            result = subprocess.run(command, capture_output=True, text=True, check=True)
            report = (directory / 'report_mock_smoke.md').read_text(encoding='utf-8')
            self.assertEqual(result.stdout.splitlines()[:2],
                             [GATES[0] + ' PASS', GATES[1] + ' FAIL'])
            self.assertNotRegex(report, '[a-zA-Z]')
            self.assertIn('第一关：有效交卷率达到百分之百（通过）', report)
            self.assertIn('第二关：至少四题有分歧且至少救回两题（未通过）', report)
            for term in ('伪硬率','假阳性污染率','nodeid','MRE','McNemar','地板效应','4臂','前缀','同上系列'):
                self.assertNotIn(term, report)
            files = list(directory.glob('smoke/*/*.json'))
            self.assertEqual(len(files), 60)
            hashes = list(map(digest, files))
            subprocess.run(command + ['--resume'], capture_output=True, check=True)
            self.assertEqual(hashes, list(map(digest, files)))
            s = evaluate('mock', 'smoke', directory)
            self.assertTrue(s['gate1'])
            self.assertFalse(s['gate2'])
            print('MOCK', s['submitted'], 'submitted,', s['failed'], 'transport_failed',
                  'gate1=', s['gate1'], 'gate2=', s['gate2'], flush=True)

    @patch('transport_dr.time.sleep')
    def test_failure_excluded_resume(self, sleep):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            def fail_one(prompt, remaining, timeout):
                data = json.loads(prompt)
                if 'previous' in data and len(data['current']) == 1:
                    raise TimeoutError
                return tr.mock(prompt, remaining, timeout)
            with patch.dict(tr.BACKENDS, mock=fail_one):
                self.assertEqual(execute('mock', 'smoke', directory), 10)
            s = evaluate('mock', 'smoke', directory)
            self.assertEqual(s['failed'], 10)
            self.assertFalse(s['gate1'])
            self.assertEqual(s['counts']['DR_keep']['n'], 0)
            self.assertIsNone(s['pairs'][3]['p'])
            path = directory / 'smoke/Q001/DR_keep.json'
            failed = load(path)
            self.assertEqual(failed['status'], 'transport_failed')
            self.assertEqual(failed['remaining']['rounds'], 11)
            self.assertEqual(execute('mock', 'smoke', directory, True), 0)
            self.assertEqual(load(path)['current'][0], failed['current'][0])
            self.assertTrue(evaluate('mock', 'smoke', directory)['gate1'])


if __name__ == '__main__':
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    result = unittest.TextTestRunner(verbosity=1).run(suite)
    if not result.wasSuccessful() or result.skipped:
        sys.exit(1)
    print('OFFLINE_TESTS_PASS')
