from pool import *
def shortlist():
    m=[]; f=collections.defaultdict(list)
    for q in frame():
        s=show(q).split(" ",1)[1]
        if q['id'][0]=='M':
            if q['args'] and 'ℂ' not in s and len(s)<=230 and 'IsLeast' not in s and not re.search('factorization|IsGreatest',s):m.append(q)
        elif 44<=len(s)<=183 and '∑' not in s and '∏' not in s and not re.search('∃!|ncard|.{1,2}Icc|Set |(\d{4})|\^\s*\d{2}|\\b(log|sqrt|exp|sin|cos|tan)\\b|[ᶜℂ]|(\\\\\\s)',s):
            if 'ℝ' in s or 'ℚ' in s:
                cat='rm' if ('≤' in q['goal'] or '≥' in q['goal']) else 're'
            elif 'ℕ' in s or 'ℤ' in s:cat='int'
            else:continue
            f[cat].append(q)
    for cat in ('int','rm','re'): m+=sorted(f[cat],key=lambda q:sha(['Gate1-screen-v1',q['decl_sha']]))[:72]
    return m
if __name__=='__main__':
    s=shortlist()
    print('review frame',len(s),collections.Counter(x['source'] for x in s))
    (D/'shortlist.txt').write_text(''.join(q['id']+'\n' for q in s))
