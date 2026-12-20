"""Audit the frozen periods after the HTTP refusals, checking subsequent retry keys separately."""
from common import *
def verify(c,meters,closed=True):
    keys=('input_tokens','cache_read_tokens','output_tokens','reasoning_tokens','total_tokens')
    refused={row[0] for row in c.execute('select id from usage where code=403')}
    checked=set();reviews=[]
    for path in sorted(EV.glob('gateway_*.json')):
        z=read(path);cap=z['frozen_as_of']
        require(fhash(ROOT/'src'/'review_403.py')==z['source'] and z['inference_calls']==0,'review provenance')
        require(z['ids']==sorted(v for v in refused if v<=cap),'refusal id inventory')
        tot=list(c.execute('select count(*),sum(prompt-cached),sum(cached),sum(completion),sum(reasoning),sum(total) from usage where code=200 and id<=?',(cap,)).fetchone())
        no=c.execute("select count(*) from seats where id<=? and json_extract(answer,'$.failure')='IndexError'",(cap,)).fetchone()[0]
        require(len(z['observations'])>=4 and seconds(z['observations'][0]['utc'],z['observations'][-1]['utc'])>=120,'insufficient sampling')
        last=z['provider_before_after'][-1]
        originals=[dict(utc=t['utc'],**{l:t[l] for l in ['label','total_calls','success_calls','failed_calls',*keys]}) for t in meters if t['utc']<=last['utc']][-4:]
        require(originals==z['provider_before_after'],'cost log boundaries')
        for v in z['observations']+[last]:
            require([v['success_calls']-meters[0]['success_calls']-no]+[v[k]-meters[0][k] for k in keys]==tot,'post-denial usage')
        for e in z['denials']:
            i=e['id']
            row=c.execute('select * from seats where id=?',(i,)).fetchone()
            require(e['code']==403 and row['status']=='failed' and all(e[k]==row[k] for k in ('id','p','arm','r','i','reqsha','response_sha','end','status')),'denial mismatch')
            if closed:
                ok=c.execute("select * from seats where p=? and arm=? and r=? and i=? and status='ok'",(e['p'],e['arm'],e['r'],e['i'])).fetchall()
                require(len(ok)==1 and ok[0]['reqsha']==e['reqsha'] and ok[0]['begin']>z['observations'][-1]['utc'],'unclear retry')
            checked.add(i)
        reviews.append(dict(file=path.name,sha=fhash(path),readings=len(z['observations']),covered=z['ids'],effective=tot[0],used=z['observations'][-1]['used']))
    require(checked==refused,'unreviewed refusal')
    return dict(reviews=reviews,http403=len(refused),receipt_mismatches=0,usage_differences=0)
if __name__=='__main__':
    c=dbopen();print(verify(c,rows(LOG/'cost.jsonl'),(ROOT/'DISPATCH_STOPPED').exists()))
