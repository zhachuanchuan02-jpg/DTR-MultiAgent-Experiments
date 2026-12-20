"""Never send or forward source labels. Blind replay checks exact prompt lineage."""
from core import *
from functools import lru_cache
@lru_cache(None)
def names():
    rows=[json.loads(l) for l in (AUDIT/'provenance_private.jsonl').read_text().splitlines()]
    return {str(r[k]).lower() for r in rows for k in ('name','alias') if r.get(k)}
label=re.compile(r'(?i)\b(?:imo|aime|amc|miniF2F|formalMATH|olymid_ref|omni_theorem|theorem_proving_zh|u_math|blue_prove|hardmath)(?=\b|_|\d)|refined_statement|autoformalization|reference solution|参考解答|provenance_private')
def suspicious(s):
    return bool(label.search(s)) or any(n in s.lower() for n in names()) or has_excerpt(s)
def blind(s):
    return '[withheld]' if suspicious(s) else s

# Compact fingerprints, no source prose is loaded in the host process.
@lru_cache(None)
def blocked():
    return {int(n):set(items) for n,items in read(AUDIT/'reference_hashes.json').items()}
def has_excerpt(s):
    text=re.sub(r'\s+','',s)
    return any(sha(text[i:i+n]) in fingerprints
               for n,fingerprints in blocked().items() for i in range(len(text)-n+1))
