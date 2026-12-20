"""Blind offline evidence only, outside the simultaneous barrier. Never materializes
the missing seat, publishes a card or changes a score or an experiment checkpoint."""
from checkpoint_audit import *
from negative import NegativeWorker
from protocol import solve_and_card
from certificates import process
def run():
    check();incomplete=rows(V/'open_requests.jsonl');db=dbopen();claims=[];z=[];qmap=read(DATA/'plan.json')['body']['questions']
    with NegativeWorker() as w:
        for row in incomplete:
            if not row['valid']:continue
            p,a,r,i=[row[x] for x in ('p','a','r','i')]
            require((p,r) in {('M151',3),('M153',5)} and a=='rep_on4' and not (folder(p,a)/f'{r}.json').exists(),'outside unscored set')
            reject_path=folder(p,a)/f'{r}.json'
            q=qmap[p];board=read(DATA/'frozen'/f'{p}.json')['body']['board']
            if r==3:private=replay.blank();peers=[];last=None
            else:
                old=read(folder(p,a)/'4.json')['body']
                private=old['priv'][i-1];last=old['board'][i-1];peers=[t for t in old['board'] if t['seat']!=i]
            req,visible,pub=replay.request(q,r,i,private,board,peers,True)
            s=db.execute('select * from seats where id=?',(row['valid'][0],)).fetchone()
            receipt=json.loads(s['answer'])
            require(s['request']==canonical(req) and row['request_sha']==s['reqsha']==sha(req) and sha(receipt)==s['response_sha'] and s['status']=='ok','receipt identity')
            outcome,private_out,card=solve_and_card(w,q,r,i,receipt,visible,pub,private,last)
            alt,a_card=replay.reconstruct(q,p,a,r,i,private,last,visible,pub,outcome,receipt,claims)
            require(alt==private_out and a_card==card and not reject_path.exists(),'unscored record')
            z.append(dict(receipt=s['id'],request=s['reqsha'],response=s['response_sha'],evidence=sha(outcome),scored=False,
               full=outcome['verified'],lemma=bool((outcome['lemma'] or {}).get('ok'))))
    db.close()
    frozen=process(0,claims,qmap,V/'outside_barriers') if claims else []
    require(len(frozen)==len(claims) and len(z)==6,'coverage')
    put(V/'unscored_evidence.json',dict(status='unscored',records=z,independent=frozen,checks=len(frozen),
           calls=0,protocol_writes=0,issued_messages=0))
    signal('six responses quarantined, not scored, further certificate checks',len(frozen))
if __name__=='__main__':run()
