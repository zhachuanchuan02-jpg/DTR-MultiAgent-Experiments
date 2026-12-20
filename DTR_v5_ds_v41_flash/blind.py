from core import *
from functools import lru_cache

@lru_cache(None)
def metadata():
    lock=read(AUDIT/'probe_lock.json')
    require(sha(lock['meta'])==lock['meta_sha'],'metadata mismatch')
    return lock['meta']

@lru_cache(None)
def fingerprints():
    return {fingerprint for row in metadata().values() for fingerprint in row['fragments']}

@lru_cache(512)
def suspicious(text):
    if re.search(r'(?i)\b(?:putnam\w*|imo\w*|aime\w*|minif2f\w*|formalmath\w*|olympi?d|omni|hardmath|blue_prove|u-math|(?:19|20)\d\d)\b|main_pool_120|provenance_private',text):return True
    compact=''.join(text.lower().split())
    if any(name.lower() in compact for row in metadata().values() for name in row['names'] if name):return True
    return any(sha(compact[pos:pos+64]) in fingerprints() for pos in range(len(compact)-63))

def blind(text):return '' if suspicious(text) else text
