"""Extra offline challenge to the wall-clock timeout, with the same Lean kernel and heartbeat limits."""
from common import *
from verifier import Worker,prepare,source
from replay import parse
class LongerWait(Worker):
    def recv(self,seconds):
        return super().recv(900 if seconds==140 else seconds)
def job():
    ev=rows(LOG/'lean_exceptions.jsonl')
    k=['M062','off4',3,2]
    require(sum(x['job']==k and x['error']=='TimeoutError' for x in ev)>=2,'no duplicate timeout')
    r=dbopen().execute("select id,answer,response_sha from seats where p=? and arm=? and r=? and i=? and status='ok'",k).fetchone()
    q=read(DATA/'plan.json')['body']['questions'][k[0]]
    ans=json.loads(r['answer']);require(sha(ans)==r['response_sha'],'changed answer')
    text=parse(ans['content'])['proof']
    return q,text,k,r['id'],prepare(q,text,{})
def run():
    q,text,k,idx,j=job()
    outfile=EV/'wall_clock_extra.json';require(not outfile.exists(),'already resolved')
    begin=utctime()
    with LongerWait() as w:
        try:res=w.verify(q,text,{})
        except TimeoutError:res=dict(ok=False,error='Lean verification timed out after 900 seconds')
    put(outfile,dict(begin=begin,end=utctime(),job=k,id=idx,source_sha=sha(source(j)),prepared=sha(j),result=res),locked=True)
    signal('extended check',k,'success',res['ok'],'timeout','timed out' in res.get('error',''))
if __name__=='__main__':run()
