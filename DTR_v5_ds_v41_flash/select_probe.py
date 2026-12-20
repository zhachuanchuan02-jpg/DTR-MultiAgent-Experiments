from protocol import *
p=ROOT.parent/'DTR_v4_astra63_low'
src={q['id']:q['source'] for q in map(json.loads,open(p/'audit/provenance_private.jsonl'))}
rows=[dict(q,source=src[q['id']]) for f in sorted((p/'pool').glob('*.jsonl')) for q in map(json.loads,open(f))]
def assign(q,n):
    return dict(q,assignment=dict(roles=[1+(i+n//4+n%4)%4 for i in range(4)]))
if __name__=='__main__':
    groups={(s,d):sorted([q for q in rows if q['source']==s and q['domain']==d],key=lambda q:sha(['ds41',q['decl_sha']])) for s in SOURCES for d in DOM}
    sample=[groups[s,d][k] for k in range(4) for d in DOM for s in SOURCES]
    for name,qs in [('cal',sample[-12:]),('probe',sample[:36])]:
        Path('pool/'+name+'.jsonl').write_text(''.join(canonical(assign(q,n))+'\n' for n,q in enumerate(qs)))
