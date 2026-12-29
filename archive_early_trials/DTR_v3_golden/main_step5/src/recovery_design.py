"""Re-derive eligibility and preassigned masks without evaluating or releasing any dose ordering."""
from recovery_finance import *
def run():
    s=selection();design=read(DATA/'plan.json');pr=design['body'];qs=pr['questions']
    require(sha(pr)==design['sha'] and fhash(DATA/'plan.json')==index()['data/plan.json']==(DATA/'plan.sha256').read_text().split()[0],'planned cohort')
    require(set(qs)=={f'M{i:03d}' for i in range(1,321)} and set(pr['inputs'])=={'SHA256SUMS','probe_run/SHA256SUMS','pool/stage2_pool.jsonl','solver/stage2_pool.jsonl'},'inputs')
    for f,h in pr['inputs'].items():require(fhash(V3/f)==h,'stage 2 anchor')
    for f,h in pr['sources'].items():require(fhash(ROOT/f)==h,'sealed source')
    sol=rows(V3/'solver/stage2_pool.jsonl');meta=rows(V3/'pool/stage2_pool.jsonl')
    require(len(sol)==len(meta)==320,'partition')
    snapshots={};free=[];roles=defaultdict(Counter)
    for i,(a,b) in enumerate(zip(sol,meta),1):
        p=f'M{i:03d}';q=qs[p];require(q['id']==p and q['source_id']==b['id'] and b['split']=='stage2_pool' and b['position']==i,'identifier')
        require(all(q[k]==a[k]==b[k] for k in ('goal','binders','opens')) and q['type_hash']==b['type_hash'] and sha(replay.decl(q))==q['decl_sha']==b['decl_sha'],'statement')
        for j,r in enumerate(q['assignment']['roles']):roles[q['domain'],j][r]+=1
        snap=read(DATA/'frozen'/(p+'.json'));prefix=block(p,'prefix')
        require(snap['sha']==sha(snap['body'])==s['origins'][p] and snap['body']['q']==q and snap['body']['solved']==prefix['solved']==any(t['verified'] for t in prefix['events']),'prefix')
        snapshots[p]=snap['sha']
        if not prefix['solved']:free.append(p)
    require(len(roles)==16 and all(row=={1:20,2:20,3:20,4:20} for row in roles.values()),'role distribution')
    require(free==s['unsolved'] and len(free)==207,'unresolved')
    cap={'alg':38,'num':38,'dis':37,'fun':37};initial=set()
    for d,need in cap.items():initial.update([p for p in free if qs[p]['domain']==d][:need])
    extra=[p for p in free if p not in initial][:150-len(initial)]
    selected=sorted(initial|set(extra))
    require(len(selected)==150 and selected==s['selected'] and set(selected)==set(s['allocation']),'preference order')
    repeat=sorted(j for priority in pr['repeat_priority'].values() for j in [x for x in priority if x<=150][:3])
    require(len(repeat)==18 and repeat==s['repeat_slots']==pr['choices']['150'] and [selected[k-1] for k in repeat]==s['repeated'],'repetition')
    masks={};actual={};groups={}
    for mode,ids in [('main',selected),('repeat',s['repeated'])]:
        counts=Counter();done=Counter();arms=0
        for p in ids:
            slot=s['allocation'][p];j=selected.index(p)
            require(slot==pr['slots'][j] and slot['slot']==j+1 and sorted(slot['mask_order'])==list(S),'slot')
            pair=''.join(map(str,sorted(slot['mask_order'][:2])))
            require(sorted(slot[mode])==sorted(('rep_' if mode=='repeat' else '')+a for a in ARMS),'arm set')
            counts[pair]+=1
            for arm in slot[mode]:
                f=DATA/'blocks'/p/(arm+'.json')
                if f.is_file():
                    block1=read(f);require(sorted(block1['reset'])==sorted(slot['mask_order'][:int(arm[-1])]) and block1['origin']==snapshots[p],'nested dose')
                    require(len(block1['events'])==12,'round quota')
                    arms+=1
            if all((DATA/'blocks'/p/(a+'.json')).is_file() for a in slot[mode]):done[pair]+=1
        require(len(counts)==6 and set(counts.values())=={len(ids)//6},'planned half pairs')
        masks[mode]=dict(counts);actual[mode]=dict(done);groups[mode]=arms
    require(groups=={'main':1500,'repeat':158},'finished sets')
    per={d:dict(pool=sum(q['domain']==d for q in qs.values()),eligible=sum(qs[p]['domain']==d for p in free),
            enrolled=sum(qs[p]['domain']==d for p in selected)) for d in cap}
    z=dict(status='PARTIAL',plan_sha=fhash(DATA/'plan.json'),gate=False,main_only=True,stage3_inputs=0,questions=320,frozen=320,solved=113,
        unresolved=207,enrolled=150,fill_from_other_domains=len(extra),by_domain=per,planned_pairs=masks,completed_pairs=actual,complete_arms=groups,role_cells=len(roles)*4)
    put(OUT/'DesignVerified.json',z);print('Precommitted question sequence and mask orders verified',per,groups)
if __name__=='__main__':run()
