"""Verify the fresh post-suspension Lean session and the exact sample sizes behind the public tables.
This checker reads only the closed main ledger, its certificates, and the local checkpoint.
"""
from common import *
from fractions import Fraction
from restoration_check import verify_backup,BASE
def verify():
    closed=read(ROOT/'MAIN_STEP5_CLOSED')
    require(closed['status']=='MAIN_STEP5_CLOSED' and not closed['stage3_authorized'],'gate')
    for name,h in closed['checks'].items():
        require(fhash(ANA/name)==h and read(ANA/name)['status']=='PASS','final audit hashes')
    stop=read(EV/'inference_complete.json')
    rec=read(ANA/'RestorationAudit.json')
    require(fhash(ANA/'restored_seats.csv')==rec['mapping'] and rec['backup_verified']==verify_backup(),'checkpoint')
    require(read(ANA/'BillingAudit.json')['resume_scope']==rec['scope'],'old/new receipt bridge')
    require(read(ANA/'BillingAudit.json')['interruption']==rec['interruption'] and fhash(ANA/'last_330.csv')==rec['subsequent_mapping'],'cancellation bridge')
    gate=read(ANA/'NetworkDenial.json')
    require(gate['closed']==fhash(ROOT/'MAIN_STEP5_CLOSED') and gate['network_calls']==gate['credential_access']==0 and not gate['single_missing_executed'],'denial')
    kernel=read(ANA/'MainStep5Audit.json')
    shards=[];positives=set();annex=set()
    for path in sorted((AUDIT/'kernel').glob('shard_*/process.json')):
        z=read(path)
        require(stop['utc']<=z['begin']<z['end']<=closed['utc'],'old kernel output')
        require(fhash(path.parent/'input.jsonl')==z['input'] and fhash(path.parent/'output.jsonl')==z['output'],'kernel transcript')
        shards.append(z)
        for j,r in enumerate(rows(path.parent/'output.jsonl')):
            if j<5:
                require(r['ok']==(j==0),'negative control')
                continue
            require(r['ok'] and r['literalHeader'] and r['forallKernel'],'clean certificate')
            require(all(set(v['axioms'])<={'propext','Classical.choice','Quot.sound'} for v in r['reports']),'axiom set')
            if r['tag'].endswith('-inline'):annex.add(r['tag'].removesuffix('-inline'))
            else:positives.add(r['tag'])
    require(len(shards)==kernel['shards'] and sum(z['n'] for z in shards)==kernel['claims']+kernel['contextual_rechecks'],'shard total')
    require(len(positives)==kernel['claims'] and annex==set(read(AUDIT/'declaration_checks.json')) and annex<=positives,'annex')
    certs=rows(AUDIT/'certified.jsonl')
    require(positives==set(r['tag'] for r in certs) and len(positives)==len(certs),'coverage')
    failed=read(AUDIT/'failure_recheck.json')
    require(len(failed)==kernel['negative']['sampled'] and all(not x['accepted'] and stop['utc']<=x['start']<=x['finish']<=closed['utc'] for x in failed),'failure replay')
    # Reconstruct the published estimates directly from round end certificates and ledger usage.
    c=dbopen();n,nt=tuple(c.execute('select n,total from totals').fetchone())
    require(n==22720 and gate['attempts']==c.execute('select count(*) from seats').fetchone()[0],'call coverage')
    rounds={}
    for p,a,r,b,t,comp,reason in c.execute("select p,arm,r,count(*),sum(total),sum(completion),sum(reasoning) from seats join usage using(id) where status='ok' group by p,arm,r"):
        require(b==4 and comp>=reason>=0,'round coverage')
        rounds[p,a,r]=t
    c.close()
    require(len(rounds)==5680 and sum(rounds.values())==nt,'effective use')
    won=set()
    for tag in positives:
        p,a,ri,k=tag.split('.')
        if k=='full':
            require(ri[0] in '12345' and ri[-1] in '1234','round and seat encoding')
            won.add((p,a,int(ri[0])))
    require(won<=set(rounds),'unknown success')
    def cells(p,a):return [(p,a,r) for r in (3,4,5)]
    def success(p,a):return int(any(key in won for key in cells(p,a)))
    sz=selection();ids=sz['selected'];rp=sz['repeated']
    sums=read(ANA/'DualStatistics.json')['main']
    require((len(ids),len(rp))==(150,18) and set(rp)<=set(ids),'cohort')
    require(sums['n']==150 and sums['repeat_n']==18 and len(sums['gamma'])==6,'statistics scope')
    median=statistics.median(sum(rounds[key] for key in cells(p,'on0')) for p in ids)
    require(2*median==sums['median_times_2'],'token benchmark')
    for a in ARMS:
        for phase_id,group,arm in [('main',ids,a),('repeat',rp,'rep_'+a)]:
            full=early=tally=0
            for p in group:
                found=False
                for key in cells(p,arm):
                    full+=rounds[key]
                    if not found:early+=rounds[key]
                    found=found or key in won
                tally+=found
            for mode,count in [('full',full),('deploy',early)]:
                claim=sums['curves'][phase_id+'/'+a+'/'+mode]
                require((claim['solved'],claim['total_tokens'])==(tally,count),'claims in primary and repeat')
        require(sum(success(p,a)!=success(p,'rep_'+a) for p in rp)==sums['flip'][a]['flip'],'flip')
        for frac in [50,75,100,125]:
            cap=math.floor(median*frac/100)
            successes=0
            for p in ids:
                left=cap
                for key in cells(p,a):
                    left-=rounds[key]
                    if left<0:break
                    if key in won:successes+=1;break
            curve=sums['cuts'][a+'/'+str(frac)]
            require((curve['cap'],curve['solved'])==(cap,successes),'equal tokens')
    tests={}
    for j in '04':
        d=Counter(success(p,'on2')-success(p,'on'+j) for p in ids)
        m=d[-1]+d[1]
        p_exact=1-sum((Fraction(math.comb(m,k),2**m) for k in range(d[1])),Fraction())
        tests[j]=str(p_exact)
        require(float(p_exact)==sums['exact'][j][3] and d[1]==sums['exact'][j][0] and d[-1]==sums['exact'][j][1],'primary p')
    require(max(map(lambda x:float(Fraction(x)),tests.values()))==sums['primary'],'joint p')
    result=dict(status='PASS',model_calls=0,gate_sha256=fhash(ROOT/'MAIN_STEP5_CLOSED'),independent_lean_processes=shards,
        positive_records=len(positives),inline_rechecks=len(annex),failure_samples=len(failed),first_clean_utc=min(z['begin'] for z in shards),
        all_fresh=True,all_after_stop=True,rounds=len(rounds),total_tokens=nt,main_curves=10,repeat_curves=10,equal_token_points=40,
        exact_p_fractions=tests,prior_index=rec['previous_index'],stage3=0,differences=0)
    put(ANA/'CloseoutCheck.json',result,locked=True)
    print('post-gate supplementary checks PASS',len(positives),len(failed),'process runs',len(shards))
if __name__=='__main__':verify()

