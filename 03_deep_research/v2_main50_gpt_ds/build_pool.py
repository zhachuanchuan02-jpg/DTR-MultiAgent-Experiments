"""Seeded, question-local MuSiQue selection. Gold never enters runtime queries."""
import json
import random
import re
from collections import Counter

from bm25 import BM25
from dr_common import ROOT, MODES, SCRIPTS, atomic, digest
from eval_dr import normalize

RAW = 'raw/musique_ans_v1.0_dev.jsonl'
SEED = 42


def serial(steps):
    return all(re.findall(r'#(\d+)', step['question']) == ([str(i)] if i else [])
               for i, step in enumerate(steps))


def leaks(row, texts):
    variants = [row['answer']] + row['answer_aliases']
    terms = {normalize(a) for a in variants}
    raw = re.compile(r'(?<!\w)(?:' + '|'.join(re.escape(a.strip()) for a in variants
                                              if a.strip()) + r')(?!\w)', re.I)
    for text in texts:
        if raw.search(text):
            return True
        normalized = ' ' + normalize(text) + ' '
        if any(' ' + term + ' ' in normalized for term in terms if term):
            return True
    return False


def inspect(row, rng):
    steps = row['question_decomposition']
    parts = list(row['paragraphs'])
    if (len(parts) != 20 or len({p['paragraph_text'] for p in parts}) != 20
            or len(steps) != int(row['id'][0]) or not serial(steps)
            or not normalize(row['answer'])):
        return 'structure'
    rng.shuffle(parts)
    docs = [dict(doc_id='D%02d' % i, text=p['paragraph_text'])
            for i, p in enumerate(parts, 1)]
    by_idx = {p['idx']: d for p, d in zip(parts, docs)}
    support = [by_idx[s['paragraph_support_idx']] for s in steps]
    if len({d['doc_id'] for d in support}) != len(steps):
        return 'structure'
    index = BM25(docs)
    hits = {h['doc_id'] for h in index.search(row['question'])}
    exposed = [d for d in docs if d['doc_id'] != support[-1]['doc_id'] or d['doc_id'] in hits]
    if leaks(row, [row['question']] + [d['text'] for d in exposed]):
        return 'leak'
    ranks = []
    for i, (step, doc) in enumerate(zip(steps, support)):
        query = re.sub(r'#\d+', ' ', step['question'])
        if i:
            query += ' ' + steps[i-1]['answer']
        top = [hit['doc_id'] for hit in index.search(query) if hit['score'] > 0]
        if doc['doc_id'] not in top:
            return 'unreachable'
        ranks.append(top.index(doc['doc_id']) + 1)
    return docs, [d['doc_id'] for d in support], support[-1]['text'], ranks


def select(audit=None):
    with (ROOT / RAW).open(encoding='utf-8') as f:
        rows = list(map(json.loads, f))
    random.Random(SEED).shuffle(rows)
    rng = random.Random(SEED)
    pool, gold = [], []
    answers, finals, questions = set(), set(), set()
    counts = Counter()
    serial_four = [r for r in rows if r['answerable'] and r['id'].startswith('4hop')
                   and serial(r['question_decomposition'])]
    raw_finals = {next(p['paragraph_text'] for p in r['paragraphs']
                       if p['idx'] == r['question_decomposition'][-1]['paragraph_support_idx'])
                  for r in serial_four}
    ranks_by_question = []
    for hop in (4, 3):
        for row in rows:
            if not row['id'].startswith(str(hop) + 'hop') or row['answerable'] is not True:
                continue
            result = inspect(row, rng)
            if isinstance(result, str):
                counts[str(hop) + '_' + result] += 1
                continue
            docs, ids, final, ranks = result
            answer = normalize(row['answer'])
            question = normalize(row['question'])
            if answer in answers or final in finals or question in questions:
                counts[str(hop) + '_duplicate'] += 1
                continue
            ranks_by_question.append(ranks)
            answers.add(answer)
            finals.add(final)
            questions.add(question)
            qid = 'Q%03d' % (len(pool) + 1)
            pool.append(dict(qid=qid, hop=hop, question=row['question'], docs=docs))
            gold.append(dict(qid=qid, hop=hop, answer=row['answer'],
                             answer_aliases=row['answer_aliases'],
                             support_doc_ids=ids, final_support_doc_id=ids[-1]))
            if len(pool) == 60:
                if audit is not None:
                    passed = sum(max(rr) <= 5 for rr in ranks_by_question)
                    audit.update(serial_four_rows=len(serial_four),
                                 serial_four_unique_final_docs=len(raw_finals),
                                 oracle_hop_top5='%d/%d' % (passed, len(pool)),
                                 oracle_rank_counts=dict(Counter(
                                     rank for rr in ranks_by_question for rank in rr)))
                return pool, gold, dict(counts)
    raise ValueError('不足 60 道符合条件的题')


def main():
    audit = {}
    pool, gold, rejected = select(audit)
    files = [RAW, *SCRIPTS]
    distribution = {}
    for name, subset in zip(MODES.values(), (slice(10), slice(10, 60))):
        distribution[name] = dict(Counter(q['hop'] for q in pool[subset]))
        for folder, rows in [('pool', pool), ('gold', gold)]:
            file = folder + '/' + folder + '_' + name + '.json'
            atomic(ROOT / file, rows[subset])
            files.append(file)
    manifest = dict(seed=SEED, distribution=distribution, rejected=rejected,
                    leaks=0, unique_answers=len({normalize(g['answer']) for g in gold}),
                    unique_final_docs=len({next(d['text'] for d in q['docs']
                                                 if d['doc_id'] == g['final_support_doc_id'])
                                           for q, g in zip(pool, gold)}),
                    **audit,
                    sha256={f: digest(ROOT / f) for f in files})
    atomic(ROOT / 'pool/manifest.json', manifest)
    print('POOL_FROZEN', distribution, rejected)


if __name__ == '__main__':
    main()
