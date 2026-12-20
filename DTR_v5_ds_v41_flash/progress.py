from run import *
import statistics
fs=list(Path('probe/calls').glob('*.json'))
calls=list(map(read,fs))
print(now(),'calls',len(fs),'last',round(time.time()-max(f.stat().st_mtime for f in fs)),'mean',round(statistics.mean(c['usage']['completion_tokens'] for c in calls)), 'length',sum(c['truncated'] for c in calls))
rows=loadqs('probe')
for s in SOURCES:
 g=[q for q in rows if q['source']==s]
 results=[read(p)['body']['solved'] for q in g for p in Path('probe/results').glob(q['id']+'-prefix-*.json')]
 print(s,sum(results),len(results))
print('rounds',len(list(Path('probe/rounds').glob('*/*.json'))))
