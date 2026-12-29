"""Frozen blind targets, stratified suffix selection and seat masks."""
from core import *
import csv,itertools,random
from collections import Counter
from verifier import check_target,declaration
SEATS=(1,2,3,4)
ARMS=('on0','on2','on4','off0','off2','off4')
DOM=('alg','num','dis','fun')
OPTIONS=dict(effort='low',format=3)
def get_questions():
    info=read(AUDIT/'offline.json')
    require(info['headers']==24 and info['failures']==240 and info['excluded']==416,'offline checks')
    for path,digest in info['hashes'].items():
        require(fhash(ROOT/path)==digest,'offline seal '+path)
    with (ROOT/'pool/manifest.csv').open(encoding='utf8',newline='') as fh:meta=list(csv.DictReader(fh))
    rows=[json.loads(x) for x in (ROOT/'pool/hard_24.jsonl').read_text().splitlines()]
    require(len(rows)==len(meta)==24,'pool size')
    qs={}
    for j,(a,m) in enumerate(zip(rows,meta)):
        p=f'H{j+1:02}'
        require(set(a)==set('id domain difficulty opens binders goal'.split()) and sha(a)==m['bare_sha256'],'pool drift')
        require(a['id']==p==m['id'] and a['domain']==m['domain']==DOM[j%4] and a['difficulty']==m['difficulty']=='H'+str(1+j//8),'stratum')
        roles=[1+(k+j//4+j%4)%4 for k in range(4)]
        qs[p]=dict(a,args=m['args'].split(),decl_sha=m['decl_sha'],type_hash=m['type_hash'],assignment=dict(roles=roles))
        check_target(qs[p])
    return qs
QS=get_questions()
def balanced(lost):
    # Water filling with a frozen hash tie break within each domain.
    require(len(set(lost))==len(lost) and set(lost)<=QS.keys(),'invalid unsolved list')
    groups={d:sorted([p for p in lost if QS[p]['domain']==d],key=lambda p:sha(['hard24-v1',p])) for d in DOM}
    return [p for row in itertools.zip_longest(*groups.values()) for p in row if p][:8]
def allocation(P):
    # For any n, assign each unordered seat pair floor or ceil(n/6) times.
    # First ensure physical seat balance, then minimize imbalance by role.
    C=list(itertools.combinations(SEATS,2)); n=len(P)
    if n==0:return {}
    rng=random.Random(int(sha(['hard24/pair/1',P]),16))
    def score(seq):
        cnt=Counter(x for pair in seq for x in pair)
        return sum((2*cnt[i]-n)**2 for i in SEATS)
    seqs=[C*(n//6)+list(s) for s in itertools.combinations(C,n%6)]
    seqs=[s for s in seqs if score(s)==min(map(score,seqs))]
    best=None
    for z in range(20000):
        x=rng.choice(seqs).copy();rng.shuffle(x)
        y=[tuple(sorted(QS[p]['assignment']['roles'][i-1] for i in a)) for p,a in zip(P,x)]
        H=Counter(y);key=(score(y),sum((6*H[k]-n)**2 for k in C))
        if best is None or key<best[0]:best=(key,x)
        if key==(n%2*4,(n%6)*(6-n%6)*6):break
    x=best[1]
    seq=['off2','on0','off4','on2','off0','on4']
    return {p:{'half':list(pair),'order':seq[i%6:]+seq[:i%6]} for i,(p,pair) in enumerate(zip(P,x))}
def resets(arm,plan):
    if arm=='prefix':return []
    return {0:[],2:plan['half'],4:list(SEATS)}[int(arm[-1])]
