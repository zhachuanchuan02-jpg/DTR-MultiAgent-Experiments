from select_probe import *
import csv,statistics
base=p/'main_stage2'
src.update({q["id"]:q["source"] for q in map(json.loads,open(base/"expansion/provenance_private.jsonl"))})
stats=[]
for f in (base/'frozen').glob('*.json'):
    ident=f.stem
    if read(f)['body']['solved']:continue
    paths=list((base/'rounds').glob(ident+'-primary-*.json'))
    if len(paths)!=30:continue
    es=[e for path in paths for e in check_sha(read(path),'v4')['events']]
    stats.append(dict(id=ident,source=src.get(ident,'extra'),solved=any(e['verified'] for e in es),on0=any(e['verified'] for e in es if e['arm']=='on0'),output=sum(e['usage']['output_tokens'] for e in es)/10,total=sum(e['usage']['total_tokens'] for e in es)/10))
for s in SOURCES+('extra',):
    g=[x for x in stats if x['source']==s]
    print(s,len(g),sum(not x['solved'] for x in g),sum(x['on0'] for x in g))
print('v4',*[statistics.mean(x[k] for x in stats) for k in ('output','total')])
v3=list(csv.DictReader(open(ROOT.parent/'DTR_v3_golden/main_step5/analysis/all_arms.csv')))
print(collections.Counter(x['phase'] for x in v3))
for phase in set(x['phase'] for x in v3):
 g=[x for x in v3 if x['phase']==phase and x['received']=='12']
 if g:print(phase,len(g),*[statistics.mean(int(x[k]) for x in g) for k in ('completion_tokens','total_tokens')])
put(ROOT/'historical.json',stats)
