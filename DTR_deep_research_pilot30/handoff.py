"""Derive both channels from successful events in the frozen first phase."""
import re
from env_dr import DIRECTIONS, parse

DOC_ID = re.compile(r'D\d{4}', re.I)
FRAGMENT_STARTS = frozenset(
    'on in at of to for with from by and but which that who as or when where whose into '
    'during after before between under over through about while because'.split())


def verify_evidence(evidence, corpus, read_doc_ids):
    docs = corpus if isinstance(corpus, dict) else {d['doc_id']: d for d in corpus}
    expected = list(dict.fromkeys(read_doc_ids))
    if not isinstance(evidence, list):
        return False, 0, len(expected), ['invalid list']
    errors = []
    if len(evidence) != len(expected):
        errors.append('missing or extra documents')
    valid = 0
    for n, item in enumerate(evidence):
        if (not isinstance(item, dict) or set(item) != {'doc_id', 'quote'}
                or not all(isinstance(v, str) for v in item.values())):
            errors.append('invalid fields at %d' % n)
            continue
        i = item['doc_id']
        if n >= len(expected) or expected[n] != i or i not in docs:
            errors.append('unread, unknown or out of order at %d' % n)
        elif docs[i]['text'] != item['quote']:
            errors.append('text mismatch at %d' % n)
        else:
            valid += 1
    return not errors, valid, max(len(evidence), len(expected)), errors


def short_answer(answer, evidence):
    value = re.sub(r'\[[^]]*\]|【[^】]*】|\([^)]*D\d{4}[^)]*\)', '', answer, flags=re.I)
    value = re.sub(r'^\s*D\d{4}\s*[:：]', '', value, flags=re.I)
    value = DOC_ID.sub('', value)
    value = re.sub(r"""["“«‘].*?["”»’]|(?<!\w)'.*?'(?!\w)|(?:^|\s)(?:quote|evidence|source)\s*:.*""",
                   '', value, flags=re.S | re.I).strip(' \t\r\n;,')
    if re.search(r"""[.。．:："“”«»‘「」『』]|(?<!\w)['’]|['’](?!\w)""", value):
        return ''
    if (len(value) > 120 or len(value.split()) > 12 or '\n' in value
            or DOC_ID.search(value) or not re.search(r'\w', value)):
        return ''
    # Match whole words even when punctuation or whitespace was changed.
    words = re.findall(r'\w+', value.casefold())
    candidate = ' ' + ' '.join(words) + ' '
    spans = [' ' + ' '.join(words[i:i + 5]) + ' ' for i in range(len(words) - 4)]
    if len(words) >= 3 and words[0] in FRAGMENT_STARTS:
        spans.append(' ' + ' '.join(words[:3]) + ' ')
    for doc in evidence:
        quote = ' ' + ' '.join(re.findall(r'\w+', doc['quote'].casefold())) + ' '
        if quote in candidate or any(span in quote for span in spans):
            return ''
    return value


def successful(turn):
    result = turn.get('result')
    return (isinstance(result, dict) and result.get('ok') is True and not result.get('error')
            and turn.get('executed', True) is True and result.get('executed', True) is True)


def extract(log, corpus):
    docs = corpus if isinstance(corpus, dict) else {d['doc_id']: d for d in corpus}
    evidence, ids = [], []
    guess = {'candidate_answer': '', 'direction': 'unknown'}
    for event in log['turns']:
        if not successful(event):
            continue
        result = event['result']
        action = parse(event['text'])
        if action['action'] == 'read_doc':
            i = action['doc_id']
            if i not in ids:
                ids.append(i)
                evidence.append({'doc_id': i, 'quote': result['text']})
        elif action['action'] == 'submit':
            guess = dict(candidate_answer=short_answer(action['answer'], evidence),
                         direction=action['direction'] if action['direction'] in DIRECTIONS
                         else 'unknown')
    if DOC_ID.search(guess['candidate_answer']):
        raise ValueError('Identifier in guess')
    ok, valid, total, errors = verify_evidence(evidence, docs, ids)
    return dict(evidence=evidence, guess=guess, zero_evidence=not ids,
                verification=dict(ok=ok, valid=valid, total=total, errors=errors))
