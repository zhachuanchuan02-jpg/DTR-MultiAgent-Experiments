"""Validate the checked-out files against the Git tree and decode all recorded JSON(L).
No scripts, serialized Python objects or generated workspaces are executed.
Usage: python checks/inventory_ams.py AMS_REPO OUTPUT_JSON
"""
import sys,hashlib,json,subprocess,csv,itertools,collections,statistics
from pathlib import Path
root,out=map(Path,sys.argv[1:])
def check(b,reason):
    if not b: raise ValueError(reason)
def git(*cmd):return subprocess.check_output(['git','-C',str(root),*cmd])
pin=git("rev-parse","HEAD").decode().strip()
check(pin=='01d0d184fbe47448c908afdca060dee4e1374b6a','revision')
files=git('ls-tree','-r','-z','HEAD').decode().split('\0')
stats=collections.defaultdict(collections.Counter);failures=[]
records=0
for x in files:
    if not x:continue
    info,name=x.split('\t',1)
    digest=info.split()[-1]
    f=root/name; data=f.read_bytes()
    check(hashlib.sha1(('blob %d\0'%len(data)).encode()+data).hexdigest()==digest,name)
    group=name.split('/')[0] if '/' in name else 'root'
    c=stats[group];c['blobs']+=1;c['bytes']+=len(data)
    if f.suffix not in ('.json','.jsonl'):continue
    c[f.suffix]+=1
    try:
        if f.suffix=='.json':json.loads(data);c['values']+=1
        else:
            for line in data.splitlines():
                if line.strip():json.loads(line);c['values']+=1
    except (ValueError,UnicodeError,RecursionError) as exc:
        failures.append([name,type(exc).__name__])
def table(filename):return list(csv.DictReader((root/filename).open()))
answers=collections.defaultdict(list); pairs=collections.defaultdict(collections.Counter)
for row in table("groupthink/results/answers.csv"): answers[(row['arm'],row['problem'])].append(row)
for (arm,_),group in answers.items():
    check(len(group)==8,'size')
    for a,b in itertools.combinations(group,2):
        pairs[arm]['n']+=1
        pairs[arm]['correct']+=int(a['ended']==b['ended']=='right')
        pairs[arm]['same_wrong']+=int(a['ended']==b['ended']=='wrong' and a['answer']==b['answer'])
for row in table('groupthink/results/pairs.csv'):
    a=pairs[row['arm']]
    check((a['n'],a['correct'],a['same_wrong'])==tuple(int(row[t]) for t in ('pairs','pairs_both_right','pairs_same_wrong')),str(a))
z=table('contingency-theory/results/scores.csv')
r={k:round(statistics.mean(float(x[k]) for x in z),6) for k in ('1x10','2x5')}
r.update(n=len(z),one_wins=sum(float(x['1x10'])>float(x['2x5']) for x in z))
report=dict(revision=pin,checked_blobs=sum(x['blobs'] for x in stats.values()),tree=stats,
   parse_exceptions=failures,pair_recount=pairs,programlab=r)
out.write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
print(report['checked_blobs'],len(failures),pairs,r)
