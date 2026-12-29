"""Count forward from immutable dispatch records. Use exact decimal units throughout."""
from spending import *
from collections import defaultdict
from datetime import datetime
PRICES=('input_tokens','cache_read_tokens','output_tokens','reasoning_tokens','total_tokens')
def norm(t):return format(t,'.4f')
def audit(complete=True):
    historical=rows(BILLS);batches=rows(LEDGER);sent=lines(FAIL)
    start=historical[0];last=historical[-1]
    assert __debug__ and start['label']=='Stage2_start'and Z(start['used'])==G15
    assert all(x['currency']=='CNY' and Z(x['used'])-G15==Z(x['delta'])for x in historical)
    assert all(a['utc']<=b['utc']for a,b in zip(historical,historical[1:]))
    split=next(x for x in historical if Z(x['used'])>G15)
    assert split['label'].startswith('M101.prefix.r1.s1.try0.post')and split['success_calls']==start['success_calls']+1
    assert abs(Z(split['delta'])-PENDING)<Z('.001')
    past=Z(split['used']);front=G15;movements=[];costrows={}
    for x in historical:
        front=max(front,Z(x['used']));costrows[x['utc']]=x,front
        if front>past:
            movements.append([x['utc'],norm(front-past),x['success_calls']-start['success_calls']]);past=front
    assert len(costrows)==len(historical)
    assert front-BASE<LIMIT
    failed={(x['batch'],x['seat']):x for x in sent}
    assert len(failed)==len(sent)
    local=0;consumed=set();pending={};recovered=0;usage=[0]*5;nc=nf=0;ex=Z('0');ids=[]
    for b in batches:
        batch=b['batch'];id=b['q'];arm=b['arm'];r=b['r'];ids.append(batch)
        with0=b['before'];with1=b['after']
        assert with0==costrows[with0['utc']][0]and with1==costrows[with1['utc']][0]and with1['utc']>=with0['utc']
        assert with0['label'].startswith(batch+'.pre') and with1['label'].startswith(batch+'.post')
        tx=read(FLIGHT/(batch+'.json'))
        assert tx['before']==with0 and tx['seats']==b['seats']and tx['batch']==batch
        assert len(b['seats'])==len(set(b['seats']))==len(tx['digests'])
        st=state(with0,costrows[with0['utc']][1],start)
        assert tx['limits']=={k:str(v) for k,v in st.items()if k!='dc'}
        assert st['dc']['success_calls']==nc and st['dc']['failed_calls']==nf and counter_vals(st['dc'])==usage
        ex=max(ex,Z(tx['inflight'])+st['exposure'])
        assert ex<LIMIT
        success=0;payloads=[];network=0;thisfail=0
        for i,h in zip(tx['seats'],tx['digests']):
            assert 1<=i<=4
            key=id,arm,r,i
            rec=read(stampfile(*key))
            assert rec['request_sha']==sha(rec['request'])==h and rec['model']=='step-5'and rec['valid']
            payloads.append(rec['request']); assert key not in consumed
            if key in pending:
                assert pending.pop(key)==h;recovered+=1
            if (batch,i)in failed:
                failure=failed[batch,i]
                assert not failure['valid']and failure['digest']==h
                if failure['http']==0:
                    assert failure['failure']in ('RemoteDisconnected','ConnectionResetError','TimeoutError','URLError','IncompleteRead','ConnectionAbortedError','SSLError','BrokenPipeError')
                    network+=1
                else:assert failure['http']in (429,500,502,503,504)
                thisfail+=1
                assert tx['utc']<=failure['utc_end']<=with1['utc']
                pending[key]=h
                continue
            assert rec['batch']==batch and i==rec['seat']
            assert with0['utc']<=tx['utc']==rec['utc_start']<=rec['utc_end']<=with1['utc']
            assert 0<=rec['latency_s']<310
            u=token_sum(rec); assert min(u)>=0 and sum(u[:3])==u[-1] and u[3]<=u[2]<=4096
            usage=[v+w for v,w in zip(usage,u)]
            nc+=1;success+=1;consumed.add(key)
        assert Z(tx['inflight'])==sum(map(ceiling,payloads)) and b['success']==success
        assert Z(with1['used'])-Z(with0['used'])==Z(b['paid'])
        paidfail=with1['failed_calls']-with0['failed_calls']
        assert 0<=paidfail<=thisfail and 0<=thisfail-paidfail<=network
        if paidfail<thisfail:
            x=read(LOG/'client_only'/(batch+'.json'))
            assert x['before_sha']==sha(with0) and x['after_sha']==sha(with1)
            assert x['unreported']==thisfail-paidfail and x['delay_s']>=115 and x['post_count']>=7
        local+=thisfail-paidfail;nf+=paidfail
        st=state(with1,costrows[with1['utc']][1],start)
        assert st['dc']['success_calls']==nc and st['dc']['failed_calls']==nf and counter_vals(st['dc'])==usage
    assert len(set(ids))==len(batches)==len(list(FLIGHT.glob('*.json')))
    assert nc==len(list(STEP.glob('*/*/*.json')))and len(sent)==nf+local==recovered and not pending
    if complete:assert nc%12==0 and all({(id,a,t,i)for t in range(1,4)for i in range(1,5)}<=consumed for id,a in {(v[0],v[1])for v in consumed})
    dc=state(last,front,start)['dc'];assert counter_vals(dc)==usage and dc['success_calls']==nc and dc['total_calls']==nc+nf
    return dict(ok=True,valid=nc,failed=nf,client_only=local,batches=len(batches),reads=len(historical),statuses=dict(Counter(str(x['http'])for x in sent)),tokens=dict(zip(PRICES,usage)),opening=norm(G15),carry=norm(Z(split['used'])-G15),peak=norm(front),cash=norm(front-Z(split['used'])),project=norm(front-BASE),max_at_risk=norm(ex),windows=movements)
if __name__=='__main__':print({k:v for k,v in audit().items()if k!='windows'})
