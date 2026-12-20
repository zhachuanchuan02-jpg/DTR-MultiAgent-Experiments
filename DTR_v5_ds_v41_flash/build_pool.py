from select_probe import *
from static_check import Worker
def args(b):
    names=[]
    depth=0
    for i,c in enumerate(b):
        if depth==0 and c in '({[':
            group=b[i+1:].split(':',1)[0].split()
            if not group or any(not re.fullmatch(r"[\w'₀-₉]+",v) or v=='_' for v in group):return None
            names+=group
        depth+=int(c in '({[')-int(c in ')}]')
    if depth or len(set(names))!=len(names):return None
    return names
def build():
    candidates=rows.copy()
    for path in sorted((ROOT.parent/'DTR_v3_golden/pool').glob('*.jsonl')):
        for q in map(json.loads,open(path)):
            if q['source']=='FormalMATH-All':
                candidates.append(seal(dict(source='FormalMATH',args=args(q['binders']),**{k:q[k] for k in ('id','binders','goal','opens','domain','type_hash')})))
    excluded={q['id'] for f in ['probe','cal'] for q in map(json.loads,open('pool/'+f+'.jsonl'))}
    hashes=set();keep=[];audit=[]
    with Worker() as w:
        for q in candidates:
            x=w.static(q)
            reason='ok'
            if not x['ok'] or x['type_hash']!=q['type_hash']:reason='static'
            elif q['type_hash'] in hashes:reason='duplicate'
            elif q['args'] is None or suspicious(declaration(q)):reason='syntax/label'
            elif q['id'] in excluded:reason='pilot'
            else:keep.append(assign(q,len(keep)))
            hashes.add(q['type_hash'])
            audit.append(dict(id=q['id'],reason=reason,check=x))
    for name,data in [('candidate_pool',keep),('static',audit)]:
        write(ROOT/'pool'/(name+'.jsonl'),''.join(canonical(q)+'\n' for q in data))
    print(collections.Counter(x['reason'] for x in audit),collections.Counter(x['source'] for x in keep))
if __name__=='__main__':build()
