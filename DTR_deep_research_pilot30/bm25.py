"""Small deterministic local Okapi BM25 index."""
import math
import re
from collections import Counter, defaultdict

STOP = frozenset("""
a an and are as at be been being but by can could did do does doing for from had
has have having he her hers him his how i if in into is it its may me might more
most my no nor not of on or our out over she should so some such than that the
their them then there these they this those through to too under up was we were
what when where which who whom whose why will with would you your about after
again all also any before between both during each further here just only other
same very while
""".split())


def tokenize(text):
    return [w for w in re.findall('[a-z0-9]+', text.lower()) if w not in STOP]


class BM25:
    def __init__(self, corpus, k1=1.5, b=0.75):
        self.docs = {d['doc_id']: d for d in corpus}
        if len(self.docs) != len(corpus) or not self.docs:
            raise ValueError("Expected nonempty corpus with unique identifiers")
        lengths = {}
        postings = defaultdict(list)
        for doc_id, doc in self.docs.items():
            counts = Counter(tokenize(doc['text']))
            lengths[doc_id] = sum(counts.values())
            for term, tf in counts.items():
                postings[term].append((doc_id, tf))
        n = len(self.docs)
        avg = sum(lengths.values()) / n or 1
        norm = {i: k1 * (1 - b + b * size / avg) for i, size in lengths.items()}
        self.weights = {}
        for term, rows in postings.items():
            idf = math.log1p((n - len(rows) + 0.5) / (len(rows) + 0.5))
            self.weights[term] = [(i, idf * tf * (k1 + 1) / (tf + norm[i]))
                                  for i, tf in rows]

    def search(self, query, k=5):
        scores = dict.fromkeys(self.docs, 0.0)
        for term in tokenize(query):
            for i, weight in self.weights.get(term, ()):
                scores[i] += weight
        return [{'doc_id': i, 'score': scores[i]} for i in
                sorted(scores, key=lambda i: (-scores[i], i))[:k]]
