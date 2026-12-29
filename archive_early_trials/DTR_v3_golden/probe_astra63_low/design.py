"""Only the sixteen authorised targets. P-numbers are never passed in a prompt."""
from core import *
import csv, io
from verifier import declaration,check_target
from collections import Counter
import itertools,random
SEATS=(1,2,3,4)
ARMS=('on0','on2','on4','off0','off2','off4')
DOM=('alg','num','dis','fun')
OPTIONS=dict(effort='low',max_tokens=4096,temperature=0.2,seed=True,format=3)
ARGS=('a b h ha','n h','','y hy h4 h8','','n h₀','x hx hxi','x hx h','a r u h₀ h₁ h₂','n hn','a b c ha hb hc h','a b h₀ h₁','a h₁ h₂','f h₀ h₁ h₂','N a h₀ h₁ h₂','f hf')
IDS='F2343 F0123 F1120 F0314 F2523 F0109 F5356 F0275 M099 F1301 F0736 F1374 F1128 F2178 F0942 F3043'.split()

def get_questions():
    path=ROOT.parent/'pool/manifest.csv'
    require(path.resolve()==path,'manifest link')
    with path.open('rb',buffering=0) as f:
        # Frozen boundary ends with the 16th record, including multiline fields.
        raw=f.read(11559)
    fields='id split position domain opens binders goal decl_sha type_hash bare_sha256'.split()
    rows=[{k:r[k] for k in fields} for r in csv.DictReader(io.StringIO(raw.decode('utf-8')))]
    require(len(rows)==16 and sha(rows)=='275b80ce40f1521cd29bccb8f65b9bd74625dd9e10616d0fa9ff0558a872a671','probe seal')
    qs={};counts=Counter()
    for j,(m,args) in enumerate(zip(rows,ARGS),1):
        t={k:m[k] for k in ('opens','binders','goal')}
        p=f'P{j:02}';dom=m['domain']
        require(m['id']==IDS[j-1] and int(m['position'])==j and m['split']=='probe','partition')
        require(sha(t)==m['bare_sha256'],'bare target')
        # Four Latin rotations within each domain. No access to outcomes.
        base=[[1,3,2,4],[4,2,3,1],[3,1,4,2],[2,4,1,3]][DOM.index(dom)]
        roles=[1+(x-1+counts[dom])%4 for x in base];counts[dom]+=1
        q=dict(t,id=p,domain=dom,source_id=m['id'],args=args.split(),decl_sha=m['decl_sha'],type_hash=m['type_hash'],assignment={'roles':roles})
        check_target(q)
        require(not re.search(r'(?im)^\s*(?:theorem|example|#|import|def|axiom|lemma)\b',declaration(q)[15:]),'invalid goal')
        qs[p]=q
    require(counts=={d:4 for d in DOM} and len({q['decl_sha'] for q in qs.values()})==16,'coverage')
    return qs
QS=get_questions()
def allocation(P):
    # For any n, assign each unordered seat pair floor or ceil(n/6) times.
    # First ensure physical seat balance, then minimize imbalance by role.
    C=list(itertools.combinations(SEATS,2)); n=len(P)
    if n==0:return {}
    rng=random.Random(int(sha(['v3-probe-16/pair/1',P]),16))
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
