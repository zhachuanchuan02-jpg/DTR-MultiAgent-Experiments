"""Verify one disputed submission independently; read-only SQLite, no network."""
from common import *
from timeout_diagnostic import LongerWait
from verifier import prepare,source,REF
from replay import parse
import socket,contextlib
from unittest.mock import patch
def check():
    k=['M147','rep_on0',4,4]
    case=dbopen().execute("select id,answer,response_sha from seats where status='ok' and p=? and arm=? and r=? and i=?",k).fetchone()
    q=read(DATA/'plan.json')['body']['questions'][k[0]]
    a=json.loads(case['answer']);b=parse(a['content'])
    require(case['id']==22218 and sha(a)==case['response_sha'] and not REF.search(b['proof']+b['justify']),'input or dependencies')
    zn=[]
    with contextlib.ExitStack() as stack:
        h=[stack.enter_context(patch.object(obj,key,side_effect=AssertionError('diagnostic offline'))) for obj,key in [(socket,'getaddrinfo'),(socket.socket,'connect'),(socket.socket,'connect_ex')]]
        with LongerWait() as w:
            for side,body in [(('L44',b['fact']),b['justify']),(None,b['proof'])]:
                j=prepare(q,body,{},side);start=utctime();pid=w.proc.pid
                try:result=w.verify(q,body,{},side)
                except TimeoutError:
                    require(seconds(start,utctime())>=899,'short timeout')
                    result=dict(ok=False,error='Lean verification timed out after 900 seconds',seconds=900)
                zn.append(dict(prepared=sha(j),source=sha(source(j)),side=bool(side),start=start,end=utctime(),pid=pid,result=result))
                signal('isolated case',k,'lemma' if side else 'full',result['ok'],result['seconds'])
        require(not any(x.called for x in h),'network attempted')
    put(EV/'dispute_22218.json',dict(job=k,receipt=case['id'],received=case['response_sha'],checks=zn,code=fhash(Path(__file__)),network_calls=0),locked=True)
if __name__=='__main__':check()
