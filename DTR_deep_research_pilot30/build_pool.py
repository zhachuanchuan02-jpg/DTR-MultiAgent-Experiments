"""Reproducible fixed-point selection on the pinned MuSiQue development file."""
from collections import Counter
import json
import random
import re
import unicodedata

from bm25 import BM25
from dr_common import ROOT, MODES, SCRIPTS, atomic, digest, normalize

RAW = 'raw/musique_ans_v1.0_dev.jsonl'
PIN = '15fa63794d18a94ce12411aca6e2327e65b6e83b0b1490efab3f1962e48abf3b'
SEED = 42


def canonical(text):
    return ' '.join(unicodedata.normalize('NFKC', text).casefold().split())


def words(text):
    return normalize(re.sub(r'[\W_]+', ' ', canonical(text)))


def mentions(row, text):
    # Test both joined and separated punctuation, including accented words.
    for transform in (normalize, words, canonical):
        haystack = transform(text)
        for alias in [row['answer'], *row['answer_aliases']]:
            term = transform(alias)
            if term and re.search(r'(?<!\w)' + re.escape(term) + r'(?!\w)', haystack):
                return True
    return False


def supports(row):
    paragraphs = {p['idx']: p['paragraph_text'] for p in row['paragraphs']}
    return [paragraphs[s['paragraph_support_idx']] for s in row['question_decomposition']]


def eligible(row, hop):
    steps = row['question_decomposition']
    return (row['answerable'] is True and row['id'].startswith(str(hop) + 'hop')
            and len(steps) == hop and len(row['paragraphs']) == 20
            and len({s['paragraph_support_idx'] for s in steps}) == hop
            and all(re.findall(r'#(\d+)', s['question']) == [str(i)]
                    for i, s in enumerate(steps[1:], 1))
            and bool(normalize(row['answer'])))


def merge(rows):
    unique = {}
    for row in rows:
        for p in row['paragraphs']:
            text = p['paragraph_text']
            unique.setdefault(canonical(text), text)
    keys = list(unique)
    random.Random(SEED).shuffle(keys)
    ids = {key: 'D%04d' % i for i, key in enumerate(keys, 1)}
    corpus = [{'doc_id': ids[k], 'text': unique[k]} for k in keys]
    return corpus, ids


def leaks(row, index, ids):
    texts = [index.docs[ids[canonical(t)]]['text'] for t in supports(row)]
    hits = [index.docs[h['doc_id']]['text'] for h in index.search(row['question'])]
    return (mentions(row, row['question']),
            any(mentions(row, t) for t in supports(row)[:-1] + texts[:-1]),
            any(mentions(row, t) for t in hits))


def selection_keys(row):
    return (canonical(row['question']), normalize(row['answer']),
            canonical(supports(row)[-1]))


def select(rows):
    rng = random.Random(SEED)
    candidates = []
    for hop in (4, 3):
        group = [r for r in rows if eligible(r, hop)]
        rng.shuffle(group)
        candidates.extend(group)
    chosen = [None] * 35
    seen_questions, seen_answers, seen_final_texts = set(), set(), set()
    rejected = set()
    rounds = []
    while True:
        # Revisit candidates that conflicted only with a now-rejected row.
        remaining = (r for r in candidates if r['id'] not in rejected)
        for i, row in enumerate(chosen):
            if row is None:
                for candidate in remaining:
                    q, answer, final_text = selection_keys(candidate)
                    if (q in seen_questions or answer in seen_answers
                            or final_text in seen_final_texts):
                        continue
                    seen_questions.add(q)
                    seen_answers.add(answer)
                    seen_final_texts.add(final_text)
                    chosen[i] = candidate
                    break
                else:
                    raise RuntimeError('候选题不足，未通过冻结检查')
        corpus, ids = merge(chosen)
        index = BM25(corpus)
        flags = [leaks(r, index, ids) for r in chosen]
        bad = [i for i, f in enumerate(flags) if any(f)]
        rounds.append(len(bad))
        if not bad:
            return chosen, corpus, ids, rounds
        for i in bad:
            rejected.add(chosen[i]['id'])
            q, answer, final_text = selection_keys(chosen[i])
            seen_questions.remove(q)
            seen_answers.remove(answer)
            seen_final_texts.remove(final_text)
            chosen[i] = None


def main():
    if digest(ROOT / RAW) != PIN:
        raise ValueError('原始文件校验失败')
    with (ROOT / RAW).open(encoding='utf-8') as f:
        rows = list(map(json.loads, f))
    chosen, corpus, ids, rounds = select(rows)
    unique_answers = len({normalize(r['answer']) for r in chosen})
    unique_final_docs = len({ids[canonical(supports(r)[-1])] for r in chosen})
    if not (len(chosen) == unique_answers == unique_final_docs == 35):
        raise RuntimeError('答案或末跳文档唯一性检查失败')
    payloads = {'pool/corpus.json': corpus}
    for mode, subset in [('smoke', chosen[:5]), ('main', chosen[5:])]:
        pool, gold = [], []
        for r in subset:
            base = dict(qid=r['id'], hop=len(r['question_decomposition']))
            support = [ids[canonical(t)] for t in supports(r)]
            pool.append(dict(base, question=r['question']))
            gold.append(dict(base, answer=r['answer'], answer_aliases=r['answer_aliases'],
                             support_doc_ids=support, final_support_doc_id=support[-1]))
        payloads['pool/pool_' + MODES[mode] + '.json'] = pool
        payloads['gold/gold_' + MODES[mode] + '.json'] = gold
    hashes = {p: digest(ROOT / p) for p in (RAW, *SCRIPTS)}
    for p, obj in payloads.items():
        atomic(ROOT / p, obj)
        hashes[p] = digest(ROOT / p)
    stats = dict(seed=SEED, raw_count=len(rows), documents=len(corpus),
                 hops=dict(Counter(r['id'][:4] for r in chosen)),
                 unique_answers=unique_answers, unique_final_docs=unique_final_docs,
                 rejected_by_round=rounds, leaks=rounds[-1],
                 leak_counts=dict(question=0, earlier_support=0, top5=0))
    atomic(ROOT / 'pool/manifest.json', dict(stats, sha256=hashes))
    print(json.dumps(stats))


if __name__ == '__main__':
    main()
