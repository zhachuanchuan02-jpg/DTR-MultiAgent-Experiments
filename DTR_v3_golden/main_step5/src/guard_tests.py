"""No network and no credential access. Accounting and fault injection against an in-memory DB."""
import sys,sqlite3
from unittest.mock import patch
from concurrent.futures import ThreadPoolExecutor
from protocol import *
import ledger as L
def run():
    failures=[]
    def reject(label,fn):
        try:fn()
        except (ValueError,L.BudgetStop,KeyError,sqlite3.IntegrityError):failures.append(label)
        else:raise AssertionError(label)
    def standard(p):
        return [fixed_request(QS[p],1,i,blank(),[],[],OPTIONS)[0] for i in SEATS]
    q=QS['M001'];req=standard(q['id'])
    with patch.object(L.urllib.request,'build_opener',side_effect=AssertionError('network')),patch.object(L.bill,'credential',side_effect=AssertionError('key read')),patch.object(L,'AUTH',EV/'offline_tests.json'),patch.object(L,'append'):
        g=L.Guard();g.db=sqlite3.connect(':memory:',isolation_level=None,check_same_thread=False)
        g.db.row_factory=sqlite3.Row;g.db.executescript(L.DDL);g.start=dict(summary_total='5000',used='321')
        def reading(cash='0'):
            return dict(idx=0,high=D(cash),held=D(g.local()[3])/1000000,accrual=D(cash)+D('.1'),ok=True)
        g.read_meter=lambda _:reading()
        reject('foreign target',lambda:g.allowed(dict(q,id='M321'),'prefix',1))
        reject('changed statement',lambda:g.allowed(dict(q,goal='False'),'prefix',1))
        reject('prefix round three',lambda:g.allowed(q,'prefix',3))
        reject('suffix before freeze',lambda:g.allowed(q,'on1',3))
        reject('duplicate seed family',lambda:L.reserve(q,1,1,req[0],True))
        reject('mismatched seat',lambda:L.reserve(q,1,2,req[0]))
        reject('model config',lambda:L.reserve(q,1,1,dict(req[0],temperature=1)))
        reject('no ticket',lambda:L.dispatch(g,None,req[0]))
        for c in ('1999.5','2000','2200'):
            g.read_meter=lambda _:reading(c)
            reject('cutoff '+c,lambda:g.allocate(q,'prefix',1,req))
        g.read_meter=lambda _:reading()
        with ThreadPoolExecutor(3) as ex:
            waves=list(ex.map(lambda p:g.allocate(QS[p],'prefix',1,standard(p)),list(QS)[:3]))
        require(g.local()==(0,0,[0]*5,1260000),'total reservation')
        reject('fourth lane',lambda:g.allocate(QS['M004'],'prefix',1,standard('M004')))
        for idx,(wid,done,tickets) in enumerate(waves,1):
            p=f'M{idx:03}';rs=standard(p)
            for seat,t in tickets.items():
                sid=g.claim(t,rs[seat-1])
                if idx==1 and seat==1:reject('ticket twice',lambda:g.claim(t,rs[seat-1]))
                good=not (idx==1 and seat==4)
                y=dict(valid=good,http=200 if good else 429,local_input=333,local_output=20 if good else 0,utc_end=utctime(),latency_s=5,
                    usage={'prompt_tokens':100,'cached_tokens':20,'completion_tokens':50,'reasoning_tokens':14,'total_tokens':150},request_sha=sha(rs[seat-1]))
                g.finish(sid,y)
                if idx==1 and seat==1:reject('duplicate response',lambda:g.finish(sid,y))
        require(g.local()==(11,1,[880,220,550,154,1650],0),'usage rollback')
        more=g.allocate(q,'prefix',1,req)
        require(list(more[2])==[4] and sorted(more[1])==[1,2,3],'retry seats')
        with g.changed:
            g.observe([429],1);g.observe([429],2);require(g.limit()==2,'throttle')
            g.cool_until=time.monotonic()-1
            for j in range(6):g.observe([],3+j)
            require(g.limit()==3,'restore')
        g.nets.shutdown();g.db.close()
    put(EV/'guard_tests.json',dict(blocked=failures,network=0,attempts_reserved=12,held_units=1260000,retried_only=[4],limit_path=[3,2,3],usage_exact=True),locked=True)
    print('guard checks',len(failures),'negative boundaries, retry, throttle, recovery, counts OK')
if __name__=='__main__':run()
