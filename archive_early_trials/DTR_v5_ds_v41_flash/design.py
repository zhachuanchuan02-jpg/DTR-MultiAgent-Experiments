"""Frozen blind targets, stratified suffix selection and seat masks."""
from core import *
import csv,itertools,random
from collections import Counter
from verifier import check_target,declaration
SEATS=(1,2,3,4)
ARMS=('on0','on2','on4','off0','off2','off4')
DOM=('alg','num','dis','fun')
OPTIONS=dict(effort='low',format=3)
from blind import metadata

def access_gate(event,args):
    if event!='open' or not isinstance(args[0],(str,bytes,Path)):return
    path=Path(os.fsdecode(args[0])).resolve()
    if ROOT not in path.parents:return
    rel=path.relative_to(ROOT)
    if (rel.parts[0] in ('pool','raw_sources','work') and str(rel)!='pool/probe_20.jsonl') or path.name in ('provenance_private.jsonl','curation_review_private.md','stage0_private.jsonl','candidates.txt','selection.txt','notes.txt'):
        raise PermissionError('outside probe scope')

sys.addaudithook(access_gate)
def get_questions():
    path=ROOT/'pool/probe_20.jsonl'
    require(fhash(AUDIT/'probe_lock.json')=='cab58d7b3d8724b1dd441073222656cd4856d7641d9d0e9ed0865c6760d9931d','unrecognized probe lock')
    require(fhash(path)==read(AUDIT/'probe_lock.json')['probe_sha'],'probe drift')
    questions={}
    for index,line in enumerate(path.read_text().splitlines()):
        row=json.loads(line);check_target(row)
        ident=row['id']
        require(ident==f'V4P{index+1:02d}' and sha(row)==metadata()[ident]['row_sha'],'bad probe')
        row['assignment']=dict(roles=[1+(seat+index//4+index%4)%4 for seat in range(4)])
        questions[ident]=row
    require(Counter(row['domain'] for row in questions.values())==Counter({domain:5 for domain in DOM}),'probe strata')
    return questions

QS=get_questions()
def balanced(lost):
    chosen=[];domains=Counter();sources=Counter();pairs=Counter()
    def label(ident):return QS[ident]['domain'],metadata()[ident]['source']
    def rank(ident):
        domain,source=label(ident)
        return domains[domain],sources[source],pairs[domain,source],sha('V4B:'+ident)
    while len(chosen)<min(10,len(lost)):
        ident=min(set(lost)-set(chosen),key=rank);chosen.append(ident)
        domain,source=label(ident);domains[domain]+=1;sources[source]+=1;pairs[domain,source]+=1
    return chosen

def allocation(P):
    C=list(itertools.combinations(SEATS,2)); n=len(P)
    if n==0:return {}
    rng=random.Random(int(sha(['v4/pair/1',P]),16))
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
