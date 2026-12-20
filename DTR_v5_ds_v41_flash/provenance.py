from select_probe import *
import tarfile
raw=p/'raw_sources'
sources=read(raw/'sources.json')
mapping={q['id']:q for q in map(json.loads,open(p/'audit/provenance_private.jsonl'))}
checks={}
for name in ('miniF2F','PutnamBench'):
    path=raw/(name+'.tgz')
    require(fhash(path)==sources[name]['sha256'],'archive drift')
    with tarfile.open(path) as tar:
        for q in rows:
            m=mapping[q['id']]
            if m['source'].split()[0]!=name:continue
            data=tar.extractfile(m['path']).read().decode()
            if name=='miniF2F':data=re.findall(r'^theorem .*?^\s*\bsorry\b',data,re.M|re.S)[int(m['key'][1:])]
            require(sha(data)==m['raw_sha'],'source drift')
            checks[q['id']]=sha(data)
formal=Path(sources['FormalMATH_all.json']['path'])
require(fhash(formal)==sources['FormalMATH_all.json']['sha256'],'formal drift')
data=read(formal)
for q in rows:
    m=mapping[q['id']]
    if m['source']!='FormalMATH':continue
    require(sha(data[m['index']]['autoformalization'])==m['raw_sha'],'formal source')
    checks[q['id']]=m['raw_sha']
print(len(checks))
put(ROOT/'pool/provenance.json',checks)
