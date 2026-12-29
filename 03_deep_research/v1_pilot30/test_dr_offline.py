"""Run with python3 -B after building the pool. No live credentials or requests."""
from collections import Counter
import contextlib
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

from bm25 import BM25
import build_pool
from dr_common import ARMS, ROOT, SCRIPTS, atomic, digest, load, normalize
from env_dr import INPUT, OUTPUT, RAW_INPUT, READ, ROUNDS, SEARCH, Stage
from eval_dr import exact_p, measure, references, score, summarize
from handoff import extract, short_answer, verify_evidence
from report_dr import GATES, gates, render
import run_dr
import transport_dr

DOCS = [dict(doc_id='D%04d' % i, text='alpha beta orange violet document %d' % i)
        for i in range(1, 8)]
QUESTION = 'alpha beta'
SUBMIT = dict(action='submit', answer='Paris', direction='relation')


def step(stage, **action):
    return stage.step(json.dumps(action))


class Offline(unittest.TestCase):
    def test_pool(self):
        manifest = load(ROOT / 'pool/manifest.json')
        self.assertEqual(len(manifest['sha256']), 16)
        for name, expected in manifest['sha256'].items():
            self.assertEqual(digest(ROOT / name), expected, name)
        self.assertEqual(digest(ROOT / build_pool.RAW), build_pool.PIN)
        self.assertEqual(manifest['leaks'], 0)
        corpus = load(ROOT / 'pool/corpus.json')
        index = BM25(corpus)
        self.assertEqual(len(corpus), manifest['documents'])
        with (ROOT / build_pool.RAW).open(encoding='utf-8') as f:
            raw = {r['id']: r for r in map(json.loads, f)}
        ids = {build_pool.canonical(d['text']): d['doc_id'] for d in corpus}
        self.assertEqual(len(ids), len(corpus))
        for doc in corpus:
            self.assertEqual(set(doc), {'doc_id', 'text'})
            self.assertRegex(doc['doc_id'], r'^D[0-9]{4}$')
            self.assertNotRegex(doc['text'], r'\b[234]hop\w*__\d+')
        seen, questions, hops = set(), set(), Counter()
        normalized_answers, final_support_doc_ids = [], []
        for mode, size in [('smoke', 5), ('main', 30)]:
            rows, _, refs = references(mode)
            self.assertEqual(len(rows), size)
            for row in rows:
                self.assertEqual(set(row), {'qid', 'question', 'hop'})
                qid, hop = row['qid'], row['hop']
                source = raw[qid]
                self.assertIn(hop, (3, 4))
                self.assertTrue(build_pool.eligible(source, hop))
                for i, part in enumerate(source['question_decomposition']):
                    self.assertEqual(re.findall(r'#(\d+)', part['question']),
                                     [str(i)] if i else [])
                self.assertEqual(source['question'], row['question'])
                self.assertEqual(refs[qid]['answer'], source['answer'])
                self.assertEqual(refs[qid]['answer_aliases'], source['answer_aliases'])
                support = [ids[build_pool.canonical(t)] for t in build_pool.supports(source)]
                self.assertEqual(len(set(support)), hop)
                self.assertEqual(refs[qid]['support_doc_ids'], support)
                self.assertEqual(refs[qid]['final_support_doc_id'], support[-1])
                normalized_answers.append(normalize(refs[qid]['answer']))
                final_support_doc_ids.append(refs[qid]['final_support_doc_id'])
                self.assertEqual(build_pool.leaks(source, index, ids), (False,) * 3)
                seen.add(qid)
                questions.add(build_pool.canonical(row['question']))
                hops[str(hop) + 'hop'] += 1
        self.assertEqual((len(seen), len(questions)), (35, 35))
        self.assertEqual(len(set(normalized_answers)), 35)
        self.assertEqual(len(set(final_support_doc_ids)), 35)
        self.assertEqual(manifest['unique_answers'], 35)
        self.assertEqual(manifest['unique_final_docs'], 35)
        self.assertEqual(dict(hops), manifest['hops'])
        print('POOL 5+30', dict(hops), 'documents', len(corpus), 'leaks 0')

    def test_bm25(self):
        one, two = BM25(DOCS), BM25(DOCS[::-1])
        for q in ['alpha', 'alpha 3', 'nothing', 'the a is']:
            self.assertEqual(one.search(q), two.search(q))
            self.assertEqual(one.search(q), one.search(q))
        self.assertEqual(one.search('3')[0]['doc_id'], 'D0003')
        self.assertEqual([r['doc_id'] for r in one.search('alpha')],
                         [d['doc_id'] for d in DOCS[:5]])

    def test_tool_limits(self):
        self.assertEqual((SEARCH, READ, ROUNDS), (6, 6, 16))
        s = Stage(QUESTION, BM25(DOCS))
        read = dict(action='read_doc', doc_id='D0001')
        self.assertFalse(step(s, **read)['ok'])
        self.assertFalse(s.step('{"action":"search","query":"alpha","query":"alpha beta"}')['ok'])
        self.assertTrue(step(s, action='search', query=QUESTION)['ok'])
        self.assertFalse(step(s, action='read_doc', doc_id='D0007')['ok'])
        for _ in range(READ):
            self.assertTrue(step(s, **read)['ok'])
        limit = step(s, **read)
        self.assertTrue(limit['soft_limit'])
        self.assertEqual(limit['remaining']['read_doc'], 0)
        for word in ('orange', 'orange', 'violet', 'alpha', 'beta'):
            self.assertTrue(step(s, action='search', query=word)['ok'])
        self.assertEqual(s.followups, 2)
        self.assertFalse(step(s, action='search', query='document')['ok'])
        self.assertEqual((len(s.reads), len(s.queries)), (READ, SEARCH))

    def test_followups_and_new_read(self):
        s = Stage(QUESTION, BM25(DOCS))
        step(s, action='search', query=QUESTION)
        for doc in DOCS[:2]:
            step(s, action='read_doc', doc_id=doc['doc_id'])
        step(s, action='search', query='orange')
        self.assertFalse(step(s, **SUBMIT)['ok'])
        step(s, action='search', query='violet')
        step(s, action='read_doc', doc_id='D0002')
        self.assertFalse(step(s, **SUBMIT)['ok'])
        step(s, action='read_doc', doc_id='D0003')
        self.assertTrue(step(s, **SUBMIT)['ok'])
        self.assertFalse(step(s, **SUBMIT)['ok'])

    def test_handoff(self):
        item = dict(doc_id='D0001', quote=DOCS[0]['text'])
        self.assertEqual(verify_evidence([item], DOCS, ['D0001'] * 2), (True, 1, 1, []))
        for bad in ([], [dict(item, quote=item['quote'][:-1])], [dict(item, extra='x')],
                    [dict(item, doc_id='D0002')], [item, item]):
            self.assertFalse(verify_evidence(bad, DOCS, ['D0001'])[0])
        for value in ('Paris [D0001] "a quotation"', 'Paris [1] (D0001)',
                      'Paris ‘some quote’', "Paris 'short quote' D0023", 'D0001: Paris',
                      'Paris source: somewhere'):
            self.assertEqual(short_answer(value, [item]), 'Paris')
        self.assertEqual(short_answer("O'Neill", [item]), "O'Neill")
        self.assertEqual(short_answer(item['quote'], [item]), '')
        self.assertTrue(extract(dict(turns=[]), DOCS)['zero_evidence'])

    def test_guess_only_blocks_fragments(self):
        fragment = 'on the border with Croatia.'
        # Anonymous IDs change when the shared corpus is rebuilt.
        doc = next(d for d in load(ROOT / 'pool/corpus.json')
                   if d['text'].startswith('The county lies in southern Hungary,'))
        self.assertIn(fragment, doc['text'])
        turns = [dict(text=json.dumps(dict(action='read_doc', doc_id=doc['doc_id'])),
                      result=dict(ok=True, **doc)),
                 dict(text=json.dumps(dict(SUBMIT, answer=fragment)),
                      result=dict(ok=True, submitted=True))]
        transfer = extract(dict(turns=turns), [doc])
        prompt = run_dr.context(QUESTION, 'DR_guess_only', None, transfer)
        self.assertEqual(prompt['guess']['candidate_answer'], '')
        evidence = transfer['evidence'] + [dict(quote='Zagreb and New York City in 1994')]
        for value in (fragment, 'on the border', 'WITH the Hungarian', 'the River Drava forms part',
                      'extra THE river, Drava forms part extra', 'fact: Croatia', 'Croatia.',
                      'Croatia “', '"the border"'):
            with self.subTest(value=value):
                self.assertEqual(short_answer(value, evidence), '')
        for value in ('Croatia', 'Zagreb', 'New York City', '1994'):
            self.assertEqual(short_answer(value, evidence), value)
        short_doc = 'rivers cross the border'
        self.assertEqual(short_answer(short_doc, [dict(quote=short_doc)]), '')

    def test_scores(self):
        ref = dict(answer='The Red, Fox!', answer_aliases=['A Swift Animal'],
                   support_doc_ids=['D0001', 'D0002'])
        for answer in ('red fox', 'SWIFT    animal.', 'The swift animal'):
            self.assertEqual(score(answer, ref), (1, 1.0))
        self.assertEqual(score('fox fox', ref), (0, 0.5))
        self.assertAlmostEqual(score('swift', ref)[1], 2 / 3)
        self.assertEqual(score('', ref), (0, 0))
        self.assertEqual(exact_p(0, 0), 1)
        self.assertEqual(exact_p(0, 5), 0.0625)
        self.assertEqual(exact_p(5, 1), 14 / 64)
        record = run_dr.phase('mock', QUESTION, 'senior', BM25(DOCS), threading.Event())
        record['answer'] = 'red fox'
        ok = measure(record, ref)
        self.assertEqual(ok['em'], 1)
        record['usage']['completion_tokens'] = OUTPUT + 1
        self.assertEqual(measure(record, ref)['em'], 0)
        bad = measure(None, ref)
        pairs = [dict(senior=ok, DR_none=bad), dict(senior=bad, DR_none=ok)]
        stats = summarize(pairs, 'DR_none')
        self.assertEqual((stats['rescued'], stats['harmed'], stats['unsubmitted']), (1, 1, 1))

    def test_budget_and_stop(self):
        def excessive(prompt, remaining, timeout):
            result = transport_dr.mock(prompt, remaining, timeout)
            result['usage'][field] = limit + 1
            return result

        for field, limit in [('completion_tokens', OUTPUT), ('prompt_tokens', RAW_INPUT)]:
            with patch.dict(run_dr.BACKENDS, mock=excessive):
                result = run_dr.phase('mock', QUESTION, 'senior', BM25(DOCS), threading.Event())
                self.assertFalse(result['compliant'])
                self.assertEqual(result['status'], 'raw_input_limit' if field == 'prompt_tokens'
                                 else 'output_limit')
                self.assertEqual(result['counts']['search'], 0)
                with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()) as out:
                    with self.assertRaises(run_dr.Stopped):
                        run_dr.run_question(dict(qid='q', question=QUESTION), Path(tmp), 'test',
                                            'mock', 'smoke', BM25(DOCS), threading.Event(), False)
                    self.assertIn('ZERO_EVIDENCE_STOP', out.getvalue())
                    self.assertEqual(load(Path(tmp) / 'q/handoff.json')['stop'], 'ZERO_EVIDENCE_STOP')
                    self.assertFalse((Path(tmp) / 'q/DR_keep.json').exists())

    def test_visible_and_raw_input(self):
        self.assertEqual((INPUT, RAW_INPUT, OUTPUT), (48000, 300000, 2000))
        index = BM25(DOCS)
        senior = run_dr.phase('mock', QUESTION, 'senior', index, threading.Event())
        transfer = extract(senior, index.docs)
        totals = []
        for backend in ('gpt', 'ds'):
            prompts = []
            actions = [dict(action='search', query='document'),
                       dict(action='read_doc', doc_id='D0001'),
                       dict(action='search', query='1'),
                       dict(action='read_doc', doc_id='D0002'), SUBMIT]

            def scripted(prompt, remaining, timeout):
                self.assertEqual(remaining, OUTPUT - len(prompts) * 30)
                prompts.append(prompt)
                text = json.dumps(actions.pop(0))
                if backend == 'gpt':
                    events = [dict(type='agent_message', text=text),
                              dict(type='turn.completed', usage=dict(input_tokens=14000,
                                   output_tokens=20, reasoning_output_tokens=10))]
                    return transport_dr.parse_codex('\n'.join(map(json.dumps, events)), prompt,
                                                    time.monotonic())
                usage = dict(prompt_tokens=500, completion_tokens=20,
                             completion_tokens_details=dict(reasoning_tokens=10))
                return transport_dr.receipt(text, usage, prompt, time.monotonic(), require_usage=True)

            with patch.dict(run_dr.BACKENDS, {backend: scripted}):
                r = run_dr.phase(backend, QUESTION, 'DR_keep', index, threading.Event(), senior, transfer)
            self.assertTrue(r['compliant'])
            self.assertEqual(r['usage']['prompt_tokens'], 70000 if backend == 'gpt' else 2500)
            total = sum(map(transport_dr.estimate, prompts))
            self.assertLess(total, INPUT)
            self.assertEqual(r['usage']['experiment_input_tokens'], total)
            self.assertEqual(total, sum(t['usage']['experiment_input_tokens'] for t in r['turns']))
            totals.append(total)
            ref = dict(answer='Paris', answer_aliases=[], support_doc_ids=[])
            self.assertTrue(measure(r, ref)['compliant'])
            for key, limit in [('prompt_tokens', RAW_INPUT), ('experiment_input_tokens', INPUT),
                               ('reasoning_tokens', OUTPUT - r['usage']['completion_tokens'])]:
                with patch.dict(r['usage'], {key: limit + 1}):
                    self.assertEqual(measure(r, ref)['em'], 0)
        self.assertEqual(*totals)
        with patch.dict(run_dr.BACKENDS, mock=self.fail):
            r = run_dr.phase('mock', 'x' * (4 * INPUT), 'senior', index, threading.Event())
        self.assertEqual((r['status'], r['turns']), ('input_limit', []))

    def test_cumulative_limits(self):
        for status, prompt_n, completion, reasoning in [
                ('raw_input_limit', 150001, 1, 0), ('output_limit', 1, 900, 101),
                ('input_limit', 1, 1, 0)]:
            def scripted(prompt, remaining, timeout):
                usage = dict(prompt_tokens=prompt_n, completion_tokens=completion,
                             reasoning_tokens=reasoning)
                return dict(text=json.dumps(dict(action='search', query=QUESTION)), usage=usage)
            question = QUESTION + (' ' * 90000 if status == 'input_limit' else '')
            with patch.dict(run_dr.BACKENDS, mock=scripted):
                r = run_dr.phase('mock', question, 'senior', BM25(DOCS), threading.Event())
            self.assertEqual(r['status'], status)
            self.assertEqual(r['counts']['search'], 1)
            self.assertEqual(len(r['turns']), 1 if status == 'input_limit' else 2)
            self.assertIn('remaining', r['turns'][-1]['result'])

    def test_first_search_and_keep_state(self):
        index = BM25(DOCS)
        senior = run_dr.phase('mock', QUESTION, 'senior', index, threading.Event())
        transfer = extract(senior, index.docs)
        for arm in ARMS:
            data = run_dr.context(QUESTION, arm, senior, transfer)
            s = Stage(QUESTION, index, data.get('evidence', ()), data.get('previous', {}).get('current'))
            self.assertEqual(s.remaining(), dict(search=6, read_doc=6, submit=1, rounds=16))
            self.assertEqual(s.first_search_done, arm == 'DR_keep')
            if arm == 'DR_keep':
                self.assertEqual(s.queries, [QUESTION, 'orange', 'violet'])
                self.assertEqual(s.reads, ['D0001', 'D0002'])
                self.assertIn('D0005', s.allowed)
                self.assertIn('orange', s.used)
                self.assertIn('document', s.sources)
                self.assertTrue(step(s, action='search', query='document')['ok'])
                self.assertEqual(s.followups, 1)
                self.assertFalse(step(s, **SUBMIT)['ok'])
                self.assertTrue(step(s, action='read_doc', doc_id='D0001')['ok'])
                self.assertTrue(step(s, **SUBMIT)['ok'])
                self.assertEqual(s.counts(), dict(search=1, read_doc=1, followups=1,
                                                  new_read=False, submit=1))
            else:
                self.assertFalse(step(s, action='search', query='unrelated')['ok'])
                allowed = arm in ('DR_both', 'DR_evidence_only')
                self.assertEqual(step(s, action='search', query='document')['ok'], allowed)
                self.assertEqual(s.followups, 0)
                self.assertTrue(step(s, action='search', query=QUESTION)['ok'])
                self.assertFalse(step(s, **SUBMIT)['ok'])

    def test_keep_excludes_unexecuted_turns(self):
        def over_budget(prompt, remaining, timeout):
            if not json.loads(prompt)['current']:
                return transport_dr.mock(prompt, remaining, timeout)
            return dict(text='unexecuted hint', usage=dict(prompt_tokens=1,
                        completion_tokens=remaining + 1, reasoning_tokens=0))

        with patch.dict(run_dr.BACKENDS, mock=over_budget):
            senior = run_dr.phase('mock', QUESTION, 'senior', BM25(DOCS), threading.Event())
        self.assertEqual(senior['status'], 'output_limit')
        self.assertEqual(senior['usage']['completion_tokens'], OUTPUT + 1)
        self.assertEqual(senior['turns'][-1]['text'], 'unexecuted hint')
        expected = run_dr.visible(senior['turns'][:1])
        previous = run_dr.context(QUESTION, 'DR_keep', senior, None)['previous']
        self.assertEqual(previous['current'], expected)
        senior['turns'].extend([dict(text='invalid', result=dict(ok=False, error='invalid')),
                                dict(text='timeout', result=dict(ok=False, error='timeout')),
                                dict(text='skipped', executed=False, result=dict(ok=True)),
                                dict(text='missing'), dict(text='empty', result=None)])
        self.assertEqual(run_dr.context(QUESTION, 'DR_keep', senior, None)['previous']['current'],
                         expected)

    def test_round_limit_and_multiple_objects(self):
        search = json.dumps(dict(action='search', query=QUESTION))

        def scripted(prompt, remaining, timeout):
            text = search if json.loads(prompt)['current'] else search + '\n' + search
            return transport_dr.receipt(text, {}, prompt, time.monotonic())

        with patch.dict(run_dr.BACKENDS, mock=scripted):
            r = run_dr.phase('mock', QUESTION, 'senior', BM25(DOCS), threading.Event())
        self.assertEqual(r['status'], 'round_limit')
        self.assertEqual(len(r['turns']), ROUNDS)
        self.assertEqual(r['turns'][0]['result']['remaining']['search'], SEARCH)
        self.assertEqual(r['turns'][-1]['result']['remaining']['rounds'], 0)
        self.assertEqual((r['violations'], r['soft_limit_hits']), (1, ROUNDS - 1 - SEARCH))

    def test_soft_limits(self):
        actions = [dict(action='search', query=QUESTION),
                   dict(action='read_doc', doc_id='D0001'),
                   dict(action='search', query='orange'),
                   dict(action='read_doc', doc_id='D0002'),
                   dict(action='search', query='violet'),
                   dict(action='search', query='alpha'),
                   dict(action='search', query='beta'),
                   dict(action='search', query='alpha'),
                   dict(action='search', query='extra'),
                   dict(action='read_doc', doc_id='D0003'),
                   *[dict(action='read_doc', doc_id='D0001')] * 4, SUBMIT]

        def scripted(prompt, remaining, timeout):
            data = json.loads(prompt)
            self.assertIn('Return EXACTLY ONE JSON object per turn (no markdown fences, '
                          'no multiple JSON objects, no extra text).', data['rules'])
            if data['current']:
                self.assertEqual(data['remaining'], data['current'][-1]['result']['remaining'])
            return transport_dr.receipt(json.dumps(actions.pop(0)), {}, prompt, time.monotonic())

        with patch.dict(run_dr.BACKENDS, mock=scripted):
            r = run_dr.phase('mock', QUESTION, 'senior', BM25(DOCS), threading.Event())
        self.assertEqual(r['status'], 'submitted')
        self.assertEqual((r['counts']['search'], r['counts']['read_doc']), (6, 6))
        self.assertEqual((r['soft_limit_hits'], r['violations']), (2, 0))
        self.assertEqual(actions, [])
        self.assertEqual(r['answer'], 'Paris')
        self.assertTrue(r['compliant'])
        results = [t['result'] for t in r['turns']]
        for n, result in enumerate(results, 1):
            self.assertEqual(set(result['remaining']), {'search', 'read_doc', 'submit', 'rounds'})
            self.assertEqual(result['remaining']['rounds'], ROUNDS - n)
        self.assertFalse(results[8]['ok'])
        self.assertEqual(results[8]['error'], 'Search limit reached (6/6). Do NOT search again; '
                         'call read_doc or submit now.')
        self.assertEqual(results[8]['remaining'], dict(search=0, read_doc=4, submit=1, rounds=7))
        self.assertTrue(results[9]['ok'])
        self.assertTrue(results[-2]['soft_limit'])
        self.assertEqual(results[-1]['remaining']['submit'], 0)
        ref = dict(answer='Paris', answer_aliases=[], support_doc_ids=[])
        scored = measure(r, ref)
        self.assertEqual((scored['em'], scored['soft_limit_hits'], scored['compliant']), (1, 2, True))
        r['turns'][8]['result'] = dict(ok=False, error='invalid')
        self.assertFalse(measure(r, ref)['compliant'])

    def test_transport_accounting(self):
        full = dict(prompt_tokens=21, completion_tokens=13, reasoning_tokens=0)
        for key in full:
            missing = full.copy()
            del missing[key]
            with self.assertRaisesRegex(transport_dr.TransportError, '缺少'):
                transport_dr.receipt('sample', missing, 'prompt', time.monotonic(), require_usage=True)
        message = json.dumps(dict(type='agent_message', text='sample'))
        with self.assertRaises(transport_dr.TransportError):
            transport_dr.parse_codex(message, '', time.monotonic())
        usage = dict(input_tokens=100, output_tokens=60, reasoning_output_tokens=40)
        stream = message + '\n' + json.dumps(dict(type='turn.completed', usage=usage))
        r = transport_dr.parse_codex(stream, '', time.monotonic())
        self.assertEqual(r['usage'], dict(prompt_tokens=100, completion_tokens=60,
                                          reasoning_tokens=40))
        fake = 'test-only-value'
        settings = (transport_dr.urlsplit('https://offline.invalid'), fake)
        with patch.object(transport_dr, 'ds_settings', return_value=settings), \
                patch.object(transport_dr.http.client, 'HTTPSConnection') as connection:
            response = connection.return_value.getresponse.return_value
            response.status = 200
            response.read.return_value = json.dumps(dict(choices=[dict(message=dict(content=fake))]))
            with self.assertRaises(transport_dr.TransportError) as caught:
                transport_dr.ds('sample', 32, 10)
            self.assertNotIn(fake, str(caught.exception))
            body = json.loads(connection.return_value.request.call_args.args[2])
            self.assertEqual(body['thinking'], {'type': 'disabled'})
            self.assertEqual(body['temperature'], 0.2)
            self.assertEqual(body['max_tokens'], 32)
            self.assertNotIn(fake, json.dumps(body))

    def test_codex_reconnect_and_failure(self):
        retry = dict(type='error', message='Reconnecting... 1/5')
        message = dict(type='item.completed', item=dict(type='agent_message', text='recovered'))
        usage = dict(input_tokens=21, output_tokens=13, reasoning_output_tokens=5)
        done = dict(type='turn.completed', usage=usage)
        stream = '\n'.join(map(json.dumps, [retry, message, done]))
        record = transport_dr.parse_codex(stream, '', time.monotonic())
        self.assertEqual(record['text'], 'recovered')
        self.assertEqual(record['usage'], dict(prompt_tokens=21, completion_tokens=13,
                                               reasoning_tokens=5))
        for events in ([message, dict(type='turn.failed'), done], [retry, done],
                       [message, dict(type='response.completed', usage=usage)],
                       [message, done, retry], [dict(type='agent_message', text=' '), done]):
            with self.subTest(events=events), self.assertRaises(transport_dr.TransportError):
                transport_dr.parse_codex('\n'.join(map(json.dumps, events)), '', time.monotonic())
        with patch.object(transport_dr, 'weekly_percent'), patch.object(transport_dr, 'ROOT', None), \
                patch.object(subprocess, 'run', return_value=subprocess.CompletedProcess([], 1, stream)), \
                self.assertRaises(transport_dr.TransportError):
            transport_dr.gpt('sample', 32, 10)

    def test_transport_blocks_secret_echoes(self):
        fake = 'test-only-key-721'
        settings = (transport_dr.urlsplit('https://offline.invalid'), fake)
        usage = dict(input_tokens=21, output_tokens=13, reasoning_output_tokens=0)
        done = json.dumps(dict(type='turn.completed', usage=usage))

        def blocked(call, *args):
            with self.assertRaises(transport_dr.TransportError) as caught:
                call(*args)
            self.assertNotIn(fake, str(caught.exception))
            self.assertEqual(str(caught.exception), '响应触发敏感信息拦截')

        with patch.dict(transport_dr.os.environ, {'DS_API_KEY': fake}, clear=True), \
                patch.object(transport_dr, 'ds_settings', return_value=settings), \
                patch.object(transport_dr.http.client, 'HTTPSConnection') as connection, \
                patch.object(transport_dr, 'weekly_percent'), patch.object(transport_dr, 'ROOT', None), \
                patch.object(subprocess, 'run') as run:
            response = connection.return_value.getresponse.return_value
            response.status = 200
            run.return_value.returncode = 0
            escaped = r'\u0074' + fake[1:]
            nested = json.dumps(dict(SUBMIT, answer=fake)).replace(fake, escaped)
            for field, value, escape in [('content', fake, False), ('content', fake, True),
                                         ('content', nested, False),
                                         ('reasoning_content', fake, True),
                                         ('metadata', [dict(debug=fake)], True)]:
                msg = {'content': 'safe', field: value}
                body = json.dumps(dict(choices=[dict(message=msg)], usage=usage))
                event = json.dumps(dict(type='agent_message', text=msg['content'], extra=msg))
                if escape:
                    body = body.replace(fake, escaped)
                    event = event.replace(fake, escaped)
                response.read.return_value = body.encode()
                run.return_value.stdout = event + '\n' + done
                blocked(transport_dr.ds, 'sample', 32, 10)
                blocked(transport_dr.gpt, 'sample', 32, 10)

            response.read.return_value = fake.encode()
            run.return_value.stdout = fake + '\n' + done
            blocked(transport_dr.ds, 'sample', 32, 10)
            blocked(transport_dr.gpt, 'sample', 32, 10)
            response.status = 403
            response.read.return_value = json.dumps(dict(error=fake)).replace(fake, escaped).encode()
            blocked(transport_dr.ds, 'sample', 32, 10)
            response.status = 200
            response.read.return_value = json.dumps(dict(choices=[dict(message=dict(content='safe'))],
                                                         usage=usage)).encode()
            run.return_value.stdout = json.dumps(dict(type='agent_message', text='safe')) + '\n' + done
            self.assertEqual(transport_dr.ds('sample', 32, 10)['text'], 'safe')
            self.assertEqual(transport_dr.gpt('sample', 32, 10)['text'], 'safe')
            with patch.object(transport_dr, 'receipt', return_value=dict(text='safe', extra=[fake])):
                blocked(transport_dr.ds, 'sample', 32, 10)
                blocked(transport_dr.gpt, 'sample', 32, 10)

    def test_isolation(self):
        index = BM25(DOCS)
        senior = run_dr.phase('mock', QUESTION, 'senior', index, threading.Event())
        data = extract(senior, index.docs)
        self.assertEqual(data['guess'], dict(candidate_answer='offline check', direction='relation'))
        for arm in ARMS:
            actual = []
            def capture(prompt, remaining, timeout):
                self.assertNotIn('gold/', prompt)
                actual.append(json.loads(prompt))
                return transport_dr.mock(prompt, remaining, timeout)
            with patch.dict(run_dr.BACKENDS, mock=capture):
                outcome = run_dr.phase('mock', QUESTION, arm, index, threading.Event(), senior, data)
            self.assertTrue(outcome['compliant'])
            p = actual[0]
            self.assertEqual(p['current'], [])
            self.assertEqual('previous' in p, arm == 'DR_keep')
            self.assertEqual('evidence' in p, arm in ('DR_evidence_only', 'DR_both'))
            self.assertEqual('guess' in p, arm in ('DR_guess_only', 'DR_both'))
            if arm == 'DR_keep':
                self.assertEqual(p['previous']['current'], run_dr.visible(senior['turns']))
                self.assertEqual(actual[-1]['previous'], p['previous'])

    def test_cli(self):
        # Keep the mock run outside the workspace, including during read-only audits.
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            for script in SCRIPTS:
                shutil.copyfile(ROOT / script, base / script)
            (base / 'pool').symlink_to(ROOT / 'pool', target_is_directory=True)

            def cli(script, *args):
                cmd = [sys.executable, '-B', script + '.py', '--backend', 'mock',
                       '--mode', 'smoke', *args]
                proc = subprocess.run(cmd, cwd=base, capture_output=True, text=True, timeout=60)
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                return proc.stdout

            cli('run_dr', '--limit', '1')
            root = base / 'run_mock'
            qid, = load(root / 'smoke/plan.json')['qids']
            directory = root / 'smoke' / qid
            paths = [directory / (name + '.json') for name in ('senior', 'handoff', *ARMS)]
            hashes = [digest(p) for p in paths]
            cli('run_dr', '--limit', '1', '--resume')
            self.assertEqual(hashes, [digest(p) for p in paths])
            atomic(paths[-1], dict(load(paths[-1]), answer='tampered'))
            cli('run_dr', '--limit', '1', '--resume')
            self.assertEqual(hashes[:-1], [digest(p) for p in paths[:-1]])
            self.assertEqual(load(paths[-1])['answer'], 'offline check')
            (base / 'gold').symlink_to(ROOT / 'gold', target_is_directory=True)
            cli('eval_dr')
            scores = load(root / 'scores_smoke.json')
            self.assertEqual(scores['n'], 1)
            self.assertEqual(set(scores['arms']), set(ARMS))
            self.assertEqual(len(scores['comparisons']), 4)
            for arm in ARMS:
                group = scores['arms'][arm]
                self.assertEqual((group['compliant'], group['unsubmitted']), (1, 0))
            output = cli('report_dr')
            for gate in GATES:
                self.assertIn(gate + ' FAIL', output)
            report = (root / 'report_mock_smoke.md').read_text(encoding='utf-8')
            self.assertEqual(render(scores), report)
            self.assertNotRegex(report, r'[a-zA-Z]|伪硬率|假阳性污染率|地板效应|4臂|前缀|同上系列')
            print('MOCK 1 question, 5 groups, resume + repair + eval + report OK')
            scores['n'] = 5
            for g in [scores['senior'], *scores['arms'].values()]:
                g['compliant'] = 5
            for n in range(6):
                scores['senior']['correct'] = n
                self.assertEqual(gates(scores), (1 <= n <= 3, True))
            scores['arms']['DR_keep']['compliant'] = 4
            self.assertFalse(gates(scores)[1])
        self.assertFalse(base.exists())


if __name__ == '__main__':
    result = unittest.main(verbosity=2, exit=False).result
    if not result.wasSuccessful():
        sys.exit(1)
    print('OFFLINE_TESTS_PASS')
