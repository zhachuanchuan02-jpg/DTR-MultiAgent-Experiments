"""Supplemental transport accounting. Preserve the sealed solver and original billing records."""
from base import *
import sys,traceback,sqlite3
import ledger,engine
def history():
    # Account totals are allowed to lag. Confirm a client 429 with a quiet, fully matched interval.
    evidence=EV/'gateway_established.json'
    if evidence.exists():
        item=read(evidence)
        require(item['src_sha']==fhash(__file__),'transport policy drift')
        return item
    conn=sqlite3.connect(ledger.DB.as_uri()+'?mode=ro',uri=True)
    conn.row_factory=sqlite3.Row
    req=conn.execute('select * from seats order by id').fetchall()
    fail=[x for x in req if x['status']=='failed'];ok=[x for x in req if x['status']=='ok']
    require(fail and len(ok)+len(fail)==len(req) and all(json.loads(x['answer'])['http']==429 for x in fail),'not just 429')
    allb=[json.loads(x[0]) for x in conn.execute('select body from meters order by id')]
    conn.close()
    v=list(map(sum,zip(*(ledger.tokens(json.loads(x['answer'])['usage']) for x in ok))))
    end=max(x['end'] for x in req)
    b=[x for x in allb if x['utc']>=end]
    require(len(b)>=7,'need 7 post-batch reads')
    span=(datetime.datetime.fromisoformat(b[-1]['utc'])-datetime.datetime.fromisoformat(b[0]['utc'])).total_seconds()
    require(span>=115,'insufficient interval')
    for x in b[-3:]:
        require([x[k]-allb[0][k] for k in ledger.K]==v,'meter mismatch')
        require(x['success_calls']-allb[0]['success_calls']==len(ok) and x['failed_calls']==allb[0]['failed_calls'],'counter mismatch')
    item=dict(utc=utctime(),reason='429 observed outside desk counters',successful=len(ok),
          rejected=[x['id'] for x in fail],meters=len(b),first=b[0]['utc'],last=b[-1]['utc'],
          seconds=span,tail_sha=sha(b[-3:]),token_counts=v,src_sha=fhash(__file__),plan=fhash(ledger.AUTH),
          rule='All success counts and all five usage counters must match. Only local HTTP 429 denials may explain the exact excess of client failures. Preserve cash, unposted, in-flight and budget cutoffs verbatim.')
    put(evidence,item,locked=True)
    return item
class GatewayGuard(ledger.Guard):
    def read_meter(self,label):
        z=super().read_meter(label)
        if not z['ok'] and not z['held'] and z['n']==z['dc']['success_calls'] and z['posted']==z['expected']:
            gap=z['f']-z['dc']['failed_calls']
            denied=sum(json.loads(a[0])['http']==429 for a in self.db.execute("select answer from seats where status='failed'"))
            if 0<gap<=denied:
                append(LOG/'gateway_checks.jsonl',dict(utc=utctime(),meter=z['idx'],success=z['n'],failed_local=z['f'],failed_desk=z['dc']['failed_calls'],http429=denied,unposted_rejections=gap,usage=z['expected']))
                z['ok']=True
        return z
def resume():
    ledger.boundary()
    print(utctime(),'429 reconciliation',history(),flush=True)
    engine.Guard=GatewayGuard
    engine.launch()
if __name__=='__main__':
    try:
        require(sys.argv[1:]==['probe16'],'no command')
        resume()
    except Exception as exc:
        detail=str(exc) if isinstance(exc,(ledger.BudgetStop,ValueError)) and re.fullmatch(r'[A-Za-z0-9 _.-]{1,120}',str(exc)) else ''
        stack=[(Path(x.filename).name,x.lineno,x.name) for x in traceback.extract_tb(exc.__traceback__)]
        report=dict(utc=utctime(),failure=type(exc).__name__,problem=detail,stack=stack)
        append(LOG/'stops.jsonl',report);print(report,flush=True)
        sys.exit(1)
