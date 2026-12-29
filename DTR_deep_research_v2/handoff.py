"""Build handoffs exclusively from successful actions and validated notes."""
import json
import re
import unicodedata

DOC_ID = re.compile(r'(?:d\d{2}|\bd\s+\d{2}\b)', re.I)
WORD = re.compile(r'[a-z0-9]+', re.I)


def words(text):
    return WORD.findall(unicodedata.normalize('NFKC', text).lower())


def windows(text):
    tokens = words(text)
    return {tuple(tokens[i:i+12]) for i in range(len(tokens)-11)}


def check_reasoning_note(note, docs):
    if not isinstance(note, str) or not 15 <= len(note.strip()) <= 1200:
        return False
    note = unicodedata.normalize('NFKC', note.strip())
    if DOC_ID.search(note):
        return False
    # Keep decimal points and common abbreviations inside sentences.
    prose = re.sub(r'\b(?:Mr|Mrs|Dr|Prof|St|Ms|e\.g|i\.e|[A-Z])\.(?=\s)', ' ', note)
    sentences = [s for s in re.split(r'[。！？]+|[.!?]+(?=[\s"”\x27]|$)', prose)
                 if re.search(r'[^\W\d_]', s)]
    overlap = windows(note)
    return 2 <= len(sentences) <= 4 and not any(overlap & windows(d['text']) for d in docs)


def candidate(answer):
    value = DOC_ID.sub(' ', unicodedata.normalize('NFKC', answer))
    value = re.sub(r'["“”«»‘’\x27]', '', value)
    value = re.split(r'[!?。！？;\n]|\.\s+(?=(?:It|This|I|The|Because|My|Another)\b)',
                     value, maxsplit=1)[0]
    value = ' '.join(value.split()).strip(' .,:[]')
    value = re.sub(r'^[-–—]\s+', '', value)
    if len(value) > 160 or len(words(value)) >= 12 or not re.search(r'\w', value):
        return ''
    return value


def verify_evidence(items, docs):
    known = {d['doc_id']: d['text'] for d in docs}
    return isinstance(items, list) and all(
        type(e) is dict and set(e) == {'doc_id', 'quote'}
        and all(type(v) is str for v in e.values())
        and e['doc_id'] in known and known[e['doc_id']] == e['quote']
        for e in items)


def evidence_from(turns, docs):
    items = []
    for turn in turns:
        result = turn['result']
        if 'text' not in result:
            continue
        action = json.loads(turn['text'])
        if action.get('action') != 'read_doc' or result['doc_id'] != action.get('doc_id'):
            raise ValueError('原文与阅读记录不符')
        items.append(dict(doc_id=result['doc_id'], quote=result['text']))
    if not verify_evidence(items, docs):
        raise ValueError('交接原文核验失败')
    return items


def guess_from(senior, docs):
    short = candidate(senior['answer'])
    note = senior['reasoning_note']
    if short and check_reasoning_note(note, docs) and not DOC_ID.search(short):
        # A quotation cannot straddle the two fields either.
        combined = windows(short + ' ' + note)
        if not any(combined & windows(d['text']) for d in docs):
            return dict(candidate_answer=short, reasoning_note=note)
    return {}


def package(arm, senior, docs):
    if arm == 'DR_none':
        return {}
    result = {}
    if arm in ('DR_keep', 'DR_evidence_only', 'DR_both'):
        evidence = evidence_from(senior['current'], docs)
        if arm == 'DR_keep':
            return {'previous': senior['current']}
        result['evidence'] = evidence
    if arm in ('DR_guess_only', 'DR_both'):
        result['guess'] = guess_from(senior, docs)
    return result
