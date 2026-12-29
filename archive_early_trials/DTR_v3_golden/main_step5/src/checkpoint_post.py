"""Consolidate the interrupted run without implying an authorization gate.
All received, locked blocks are eligible for verification. Comparative statistics
use all 150 primary and only the 13 complete repeated question families.
"""
from common import *
from checkpoint_audit import check,cohort,included,BASE,V,OUT
import certificates,stats_b,knowledge,knowledge_b,dual
def context(m):
    m.ANA=OUT;m.AUDIT=V;m.selection=cohort;m.all_experiments=included
def kernel():
    check()
    early=read(AUDIT/'primary_compilations.json')
    scope=read(AUDIT/'primary_scope.json')
    fixed=[j for j in rows(V/'clean_jobs.jsonl') if not j['case']['tag'].split('.')[1].startswith('rep_')]
    require(early['claims']==early['accepted']==len(fixed) and sha(fixed)==early['sha']==scope['primary_digest'],'independent scope drift')
    original=certificates.process;context(certificates)
    def validate(index,tasks,qs,location):
        if index<len(scope['slices']):
            require((AUDIT/'kernel'/f'shard_{index:03d}'/'process.json').exists(),'missing worker')
            location=AUDIT/'kernel'
        return original(index,tasks,qs,location)
    certificates.process=validate
    certificates.concurrent.futures.ThreadPoolExecutor=Solo
    certificates.run()
from concurrent.futures import ThreadPoolExecutor
class Solo(ThreadPoolExecutor):
    def __init__(self,*args,**kwargs):super().__init__(1)
def negative():
    check()
    z=read(V/'kernel.json');neg=read(V/'negative.json')
    require(z['accepted']==z['claims']==z['strict_type_matches']==z['kernel_equivalent']==z['declaration_hash_matches'] and neg['unexpected_success']==0,'unresolved proof')
    put(OUT/'MainStep5Audit.json',dict(status='INTERIM',coverage='completed synchronous rounds only',valid_in_barriers=22208,not_in_barriers=6,**z,negative=neg))
def groups():
    check();context(knowledge);context(knowledge_b)
    if not (V/'knowledge'/'groups.json').exists():
        knowledge.semantic();knowledge.test_one_step()
    knowledge.path_a();knowledge_b.run()
def independent():
    check();context(stats_b)
    raw=stats_b.raw
    scope=set(included())
    def relevant():
        u,w,s,c=raw()
        return {k:q for k,q in u.items() if k in scope},{k:q for k,q in w.items() if k in scope},s,c
    stats_b.raw=relevant;stats_b.run()
    totals,errors=dual.compare(read(V/'statsA.json'),read(V/'statsB.json'))
    if errors:put(V/'stats_disagreements.json',errors)
    require(not errors,'interim statistical discrepancy')
    signal('paired outputs',sum(totals.values()),'identical')
def resources():
    check()
    db=dbopen();args=('prompt_tokens','uncached','cached','completion_tokens','reasoning_tokens','total_tokens','nonreasoning_output','output_plus_reason_literal','cl100k_input','cl100k_output','cash_cny','accrued_cny','calls')
    rs=csvrows(OUT/'arms.csv');ok=set(included());import allocate_b
    from checkpoint_settlement import extra
    _,cash,_=allocate_b.reconstruct(db,extra())
    require(len(rs)==len(ok) and {(x['p'],x['arm']) for x in rs}==ok,'paired set')
    wins=defaultdict(list)
    for e in rows(V/'certified.jsonl'):
        p,a,z,k=e['tag'].split('.')
        if k=='full':wins[p,a].append(int(z[0])-(0 if a=='prefix' else 2))
    used=defaultdict(Counter);post=defaultdict(Counter);prefix=defaultdict(Counter);tests=0
    past=defaultdict(Counter);callcounts=Counter()
    for row in db.execute("select s.id,s.p,s.arm,s.r,u.prompt,u.cached,u.completion,u.reasoning,u.total,u.visible_in,u.visible_out from usage u join seats s using(id) where status='ok'"):
        x=row['p'],row['arm'];callcounts[x]+=1
        if x not in ok:continue
        rr=row['r']-(0 if x[1]=='prefix' else 2)
        vals=[row['prompt'],row['prompt']-row['cached'],row['cached'],row['completion'],row['reasoning'],row['total'],row['completion']-row['reasoning'],row['completion']+row['reasoning'],row['visible_in'],row['visible_out'],*[D(n)/10**10 for n in cash[row['id']]],1]
        v=dict(zip(args,vals));used[x].update(v);prefix[x[0]].update(v);past[x,rr].update(v)
        if rr<=min(wins[x] or [3]):post[x].update(v)
    require(sum(callcounts.values())==22214 and sum(v['calls'] for v in used.values())==22120,'receipt exclusion')
    for r in rs:
        key=r['p'],r['arm']
        require(int(r['first'])==min(wins[key] or [0]) and int(r['solved'])==int(bool(wins[key])),'success time')
        for lead,v in [('',used),('deploy_',post)]:
            for k in args:
                require(D(r[lead+k])==v[key][k],'resource mismatch');tests+=1
    for r in csvrows(OUT/'rounds.csv'):
        x=(r['p'],r['arm']),int(r['within'])
        for k in args:require(D(r[k])==past[x][k],'round counter');tests+=1
    for r in csvrows(OUT/'questions.csv'):
        for k in args:require(D(r[k])==prefix[r['p']][k],'question counter');tests+=1
    for r in csvrows(OUT/'all_arms.csv'):
        require(callcounts[r['p'],r['arm']]==int(r['received']),'all-arm presence');tests+=1
    views=[]
    for a in ARMS:
        for label,stream in [('full',used),('deploy',post)]:
            for front in (0,1):
                cost=Counter();solved=0
                for p in cohort()['selected']:
                    cost.update(stream[p,a]);solved+=int(bool(wins[p,a]))
                    if front:cost.update(stream[p,'prefix'])
                views.append(dict(arm=a,mode=label,include_prefix=front,n=150,solved=solved,**dict(cost)))
    table(OUT/'resource_views.csv',views)
    d=read(OUT/'BillingAudit.json');require(d['cash_differences']==d['token_differences']==0,'charges')
    put(OUT/'Resources.json',dict(status='INTERIM',comparisons=tests,differences=0,primary=150,repeat=13,paired_receipts=22120,unpaired=94,actual=22214))
    signal('resource tests',tests,'all matched')
def summarize():
    check()
    totals={};errors=[];paths={}
    for kind in ('stats','knowledge'):
        a,b=[V/(kind+i+'.json') for i in ('A','B')]
        paths.update({u.name:fhash(u) for u in (a,b)})
        counts,problems=dual.compare(read(a),read(b));totals[kind]=counts;errors+=problems
    if errors:put(V/'comparison_errors.json',errors)
    require(not errors and read(OUT/'Resources.json')['differences']==0,'dual comparison')
    t=read(V/'statsA.json')
    require(t['n']==150 and t['repeat_n']==13,'no silent padding')
    scalars=sum(sum(x.values()) for x in totals.values())
    z=dict(status='INTERIM',final=False,primary=150,repeats=13,missing_repeats=5,excluded_valid=94,tolerance=0,differences=0,
           scalar_counts=totals,scalar_comparisons=scalars,component_hashes=paths,knowledge_micro=read(V/'knowledge_micro.json'),
           bootstrap=dict(draws=20000,seed=20261215,holm=6),main=t,knowledge=read(V/'knowledgeA.json'))
    put(OUT/'DualStatistics.json',z)
    signal('checkpoint only, equal scalars',scalars,'no ranking released')
if __name__=='__main__':
    actions={'kernel':kernel,'negative':negative,'knowledge':groups,'stats':independent,'resources':resources,'summary':summarize}
    for name in sys.argv[1:]:actions[name]()
