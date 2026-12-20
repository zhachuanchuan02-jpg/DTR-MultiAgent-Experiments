"""Billing path B. SQL windows, request/receipt join and reverse differences. No path A imports."""
from common import *
def run():
    c=dbopen()
    require(c.execute('pragma integrity_check').fetchone()[0]=='ok' and not c.execute('pragma foreign_key_check').fetchall(),'sqlite structure')
    files=rows(LOG/'cost.jsonl');js=rows(AUDIT/'request_replay.jsonl')
    meters=[dict(json.loads(x['body']),idx=x['id']) for x in c.execute('select * from meters order by id')]
    require(meters==files,'numeric mirror')
    import edge
    refusal_check=edge.verify(c,meters)
    import resume_manifest
    resume_scope=resume_manifest.reconcile(c)
    import interrupt_audit
    interrupt_check=interrupt_audit.verify(c,meters)
    # Convert exact decimal strings to integers before the window scan.
    c.create_function('money_ticks',1,lambda s:int(D(s)*100000000))
    def ticks(x):return D(x)/D(100000000)
    x=c.execute("""WITH a AS (SELECT id, money_ticks(used) uu, json_extract(body,'$.total_calls') n,
        json_extract(body,'$.total_tokens') t FROM meters),
       b AS (SELECT id,max(uu) OVER (ORDER BY id ROWS UNBOUNDED PRECEDING) h FROM a),
       d AS (SELECT id,h-lag(h) OVER (order by id) dh FROM b)
       SELECT sum(dh),(SELECT uu FROM a WHERE id=1),
              (SELECT max(uu) FROM a WHERE n=(select n from a where id=1) AND t=(select t from a where id=1)),
              (SELECT max(h) FROM b) FROM d""").fetchone()
    cash,begin,pre,top=map(ticks,x)
    require(top-begin==cash and not any(D(f['used'])*10**8%1 for f in meters),'cash precision')
    columns=['input_tokens','cache_read_tokens','output_tokens','reasoning_tokens','total_tokens']
    def reverse(col):
        return sum(a[col]-b[col] for a,b in zip(meters[:0:-1],meters[-2::-1]))
    v=[reverse(k) for k in columns]
    live=c.execute("""select count(*),sum(json_extract(answer,'$.usage.prompt_tokens')),
       sum(coalesce(json_extract(answer,'$.usage.cached_tokens'),json_extract(answer,'$.usage.prompt_cache_hit_tokens'),json_extract(answer,'$.usage.cache_read_input_tokens'),0)),
       sum(json_extract(answer,'$.usage.completion_tokens')),sum(coalesce(json_extract(answer,'$.usage.reasoning_tokens'),0)),sum(json_extract(answer,'$.usage.total_tokens')),
       sum(json_extract(answer,'$.local_input')),sum(json_extract(answer,'$.local_output'))
       from seats where status='ok'""").fetchone()
    sqlsum=list(c.execute("""select count(*),sum(prompt-cached),sum(cached),sum(completion),sum(reasoning),sum(total),sum(visible_in),sum(visible_out)
       from usage where code=200""").fetchone())
    vm=[live[1]-live[2],*live[2:]]
    missing={row['id'] for row in c.execute("select id from seats where status='failed' and json_extract(answer,'$.failure')='IndexError'")}
    checked={};previous=0
    for row in c.execute("select v from state where k like 'no_choice.%'"):
        info=json.loads(row[0]);path=EV/('empty_'+str(info['ids'][0])+'.json');g=read(path)
        require(fhash(path)==info['evidence'] and info['ids']==g['ids'] and len(g['readings'])>=7,'empty receipt')
        require(all(all(x==0 for x in z['deltas']) and z['counts']['success_calls']==g['success_before']+g['other_no_choice']+len(g['ids']) for z in g['readings']),'unexpected successes')
        k=g['readings'][0]['idx'];cut=meters[k-1]['utc']
        paid=list(c.execute("select count(*),sum(prompt-cached),sum(cached),sum(completion),sum(reasoning),sum(total) from usage join seats using(id) where status='ok' and end<=?",(cut,)).fetchone())
        for y in g['readings']:
            met=meters[y['idx']-1]
            require([met['success_calls']-meters[0]['success_calls']-g['other_no_choice']-len(g['ids'])]+[met[k]-meters[0][k] for k in columns]==paid,'actual no-choice evidence')
        for key,h in zip(g['ids'],g['receipts']):
            require(key not in checked and c.execute('select response_sha from seats where id=?',(key,)).fetchone()[0]==h,'receipt identity')
            checked[key]=h
    require(set(checked)==missing,'no-choice mismatch')
    require(sqlsum==[live[0]]+vm and v==vm[:5] and live[0]+len(missing)==reverse('success_calls') and live[0]==len(js),'SQL token mismatch')
    a=c.execute('select * from totals').fetchone()
    require(list(a)[3:8]==v and a['n']==live[0],'atomic counters')
    jx=set(k for z in js for k in z['seat_ids'])
    group=c.execute("""select p,arm,r,i,count(*) all_n,sum(status='ok') wins,max(attempt) last,
         max(case when status='ok' then attempt end) a,count(distinct reqsha) variants from seats group by p,arm,r,i""")
    for e in group:
        require(e['all_n']==e['last']==e['a'] and e['wins']==e['variants']==1,'duplicate or changed retry')
    refusals=Counter();attempt_ids=set();units=defaultdict(lambda: [0]*7)
    receipt=iter(csvrows(ANA/'calls.csv'))
    per_request=0;posted=D(0);unposted=D(0)
    for q in c.execute("""select s.*,u.prompt,u.cached,u.completion,u.reasoning,u.total,u.visible_in,u.visible_out,u.code,u.seconds from seats s join usage u on u.id=s.id order by s.id"""):
        x=next(receipt);attempt_ids.add(q['id'])
        require((q['id'],q['p'],q['arm'],q['r'],q['i'],q['reqsha'],q['response_sha'],q['code'])==
                (int(x['id']),x['p'],x['arm'],int(x['r']),int(x['seat']),x['request_sha'],x['response_sha'],int(x['http'])),'row key')
        if q['id'] in interrupt_audit.IDS:
            require(q['seconds'] is None and x['latency_s']=='' and x['reason']=='ExternalCancellationNoReceipt' and not int(x['valid']),'missing-latency exception')
        else:require(q['seconds']==float(x['latency_s']),'wire latency')
        require(q['visible_in']==int(x['cl100k_input']) and q['visible_out']==int(x['cl100k_output']),'cl100k or latency')
        posted+=D(x['cash_cny']);unposted+=D(x['pending_est_cny'])
        if q['status']=='ok':
            values=[q[k] for k in ['prompt','cached','completion','reasoning','total','visible_in','visible_out']]
            require(values==[int(x[k]) for k in ('prompt_tokens','cached','completion_tokens','reasoning_tokens','total_tokens','cl100k_input','cl100k_output')],'per-call counter')
            require(values[0]+values[2]==values[4] and values[0]-values[1]==int(x['uncached']),'per-call relation')
            k=(q['p'],q['arm']);units[k]=[a+b for a,b in zip(units[k],values)]
            per_request+=1
        else:
            require(q['status']=='failed' and q['prompt'] is None and x['prompt_tokens']=='' and not D(x['cash_cny']),'rejected seat')
            refusals[q['code']]+=1
    require(attempt_ids==jx and next(receipt,None) is None and per_request==live[0],'metadata coverage')
    require(set(units)==set(all_experiments()),'unplanned arms')
    require(0<=sum(refusals.values())-len(missing)-reverse('failed_calls')<=refusals[429]+refusals[0]-len(missing) and reverse('total_calls')==reverse('success_calls')+reverse('failed_calls'),'failures')
    require(posted==top-pre,'reconstruction of posts')
    a=read(AUDIT/'ledgerA.json')
    require(v==a['counts']['token_totals'] and int(a['counts']['successes'])==live[0] and a['counts']['visible']==list(live[6:]),'totals vs A')
    require(DecimalCheck(a['cash'],begin,pre,top,cash) and unposted==D(a['allocation']['tail_cny']),'cash vs A')
    table(AUDIT/'tokens_sql.csv',[dict(p=p,arm=b,prompt_tokens=w[0],cached=w[1],completion_tokens=w[2],reasoning_tokens=w[3],total_tokens=w[4],cl100k_input=w[5],cl100k_output=w[6]) for (p,b),w in sorted(units.items())])
    from allocate_b import verify
    allocation_check=verify(c,ANA,AUDIT)
    require(D(allocation_check['pending'])==unposted,'tail disagreement')
    c.close()
    second=dict(successes=live[0],no_choice=len(missing),provider_successes=reverse('success_calls'),token_totals=v,visible=vm[-2:],attempts=len(jx),rejected=dict(refusals),
        posted_total=str(cash),carry=str(pre-begin),current_cash=str(posted),unposted_estimate=str(unposted),arm_rows=len(units),diff=0)
    put(AUDIT/'ledgerB.json',second)
    result=dict(status='PASS',A=a,B=second,refusal_check=refusal_check,resume_scope=resume_scope,interruption=interrupt_check,allocation_check=allocation_check,cash_differences=0,token_differences=0,repeated_success=0,seat_discrepancies=0,call_file=fhash(ANA/'calls.csv'))
    put(ANA/'BillingAudit.json',result);signal('L2',second)
def DecimalCheck(z,base,prior,top,cash):
    return [D(z[k]) for k in ('opening','peak','all_increment','billed','carry')]==[base,top,cash,top-prior,prior-base]
if __name__=='__main__':run()
