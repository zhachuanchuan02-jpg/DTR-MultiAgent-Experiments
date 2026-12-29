"""Synthetic regression test. Temporary inputs have no connection to the immutable experiment."""
from common import *
import money,common,stats_a,stats_b,dual,control,random,tempfile
def test(ta):
    for mod in (common,stats_a,stats_b,control,dual,money):
        for key,k in zip(('DATA','ANA','AUDIT','LOG'),('data','analysis','audit','logs')):
            path=ta/k;path.mkdir(exist_ok=True);setattr(mod,key,path)
    data,ana,au,log=(getattr(common,v) for v in ('DATA','ANA','AUDIT','LOG'))
    rng=random.Random(4331)
    ids=[f'simulated{i}' for i in range(26)];selected=ids[:21];rep=ids[:6]
    qs={p:dict(source_id=p,domain=list(DOMAIN)[i%4]) for i,p in enumerate(ids)}
    sel=dict(selected=selected,repeated=rep,allocation={p:dict(mask_order=rng.sample(S,4),main=ARMS,repeat=['rep_'+a for a in ARMS]) for p in selected})
    put(data/'plan.json',dict(body=dict(questions=qs,priority=ids)));put(data/'selection.json',sel)
    db=sqlite3.connect(log/'main.sqlite')
    db.executescript("create table seats(id integer primary key,p,arm,r,i,answer,status,begin,end);create table usage(id,prompt,cached,completion,reasoning,total,visible_in,visible_out);")
    calls=[];certs=[];tim=[];sumfees=D(0)
    for p,a in all_experiments():
        prefix=a=='prefix';records=[];first=None
        mask=[] if prefix else sel['allocation'][p]['mask_order'][:int(a[-1])]
        for r in ([1,2] if prefix else [3,4,5]):
            events=[]
            for i in S:
                j=len(calls)+1;success=(rng.random()<.055 if not prefix else p not in selected)
                reply=rng.choice(['','PROOF\nby\n  simp','PROOF\n:= by\n  exact (by simp)','PROOF\nlinarith','PROOF\nrfl','PROOF\nomega','PROOF\nconstructor'])
                body=stats_b.parse(reply)['proof']
                err=None if success else 'invalid simulated proof'
                tt=stats_b.tactics(body);finish=rng.choice(['length','stop','stop','stop'])
                y=dict(round=r,seat=i,tactics=tt,error=stats_b.errhash(err,body),attempted=bool(body),full=dict(ok=success,error=err),
                    verified=success,finish=finish,role=i,action=sha(body),has_action=bool(body),lemma=None,shared=False)
                begin='2026-12-14T12:00:01.060+00:00';end='2026-12-14T12:00:02.120+00:00'
                events.append(y);records.append(y)
                if success:certs.append(dict(tag=f'{p}.{a}.{r}{i}.full'))
                hit=rng.randrange(300);miss=300+rng.randrange(600);non=150+rng.randrange(520);reason=rng.randrange(1300);h=hit+miss;z=non+reason
                v=D(7026377*miss+724626*hit+18896265*z)/10**12
                sumfees+=v
                calls.append(dict(id=j,p=p,arm=a,r=r,seat=i,valid=1,prompt_tokens=h,uncached=miss,cached=hit,completion_tokens=z,total_tokens=h+z,reasoning_tokens=reason,
                   output_plus_reason_literal=z+reason,nonreasoning_output=non,cl100k_input=h+1,cl100k_output=non+1,cash_cny=None,accrued_cny=None))
                raw=dict(utc_start=begin,usage=dict(prompt_tokens=h,cached_tokens=hit,completion_tokens=z,reasoning_tokens=reason,total_tokens=h+z),content=reply,finish=finish)
                db.execute('insert into seats values (?,?,?,?,?,?,?,?,?)',(j,p,a,r,i,canonical(raw),'ok',begin,j))
                db.execute('insert into usage values (?,?,?,?,?,?,?,?)',(j,h,hit,z,reason,h+z,h+1,non+1))
            put(folder(p,a)/(str(r)+'.json'),dict(body=dict(events=events,times=dict(begin=begin,verified=end))))
            tim.append(dict(p=p,arm=a,r=r,total=1.06))
        put(data/'blocks'/p/(a+'.json'),dict(events=records,reset=mask,solved=any(e['verified'] for e in records)))
    db.commit();db.close()
    table(ana/'chronology.csv',tim)
    for x in calls:
        x['v2_weight']=money.model([x['uncached'],x['cached'],x['completion_tokens']]);x['end']=x['id']
    b=[dict(idx=j+1,used=str(round(sum(x['v2_weight'] for x in calls[:n]),4)),success_calls=n,utc=str(j)) for j,n in enumerate([0,20,len(calls)//2,len(calls)])]
    money.allocate(b,dict(opening='0',carry='0',billed=b[-1]['used'],balance='5000'),calls,[])
    put(au/'ledgerB.json',dict(unposted_estimate=0))
    put(ana/'BillingAudit.json',dict(A=dict(counts=dict(token_totals=[sum(x['total_tokens'] for x in calls)]))))
    (au/'certified.jsonl').write_text(''.join(canonical(x)+'\n' for x in certs))
    stats_a.run();stats_b.run()
    t=read(au/'statsA.json');d,err=dual.compare(t,read(au/'statsB.json'))
    if err:print(err[:6])
    require(not err,'not identical')
    print('simulation only, zero differences, scalars',sum(d.values()))
    if '--plots' in sys.argv:
        import charts
        charts.FIG=ta/'simulated_figures'
        charts.dose(t);charts.efficiency(t)
        charts.mechanisms(t,{a+'/strict':dict(groups=12,accessible=12-3*int(a[-1]),used=4-int(a[-1])) for a in ARMS})
        charts.stability(t)
        print('temporary plots',len(list(charts.FIG.glob('*'))))
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=ROOT/'work',prefix='SIMULATED_ONLY_') as z:test(Path(z))
