"""Offline tests. Stub the network and use only an in-memory ledger."""
from protocol import *
import ledger as l
import sqlite3,unittest.mock as mock,threading
from concurrent.futures import ThreadPoolExecutor
def run():
    report=[]
    def fail(name,cb):
        try:cb()
        except (ValueError,l.BudgetStop,KeyError,sqlite3.IntegrityError):report.append(name)
        else:raise AssertionError(name)
    q=QS['P01']
    req=[fixed_request(q,1,i,blank(),[],[],OPTIONS)[0] for i in SEATS]
    with mock.patch.object(l.urllib.request,'build_opener',side_effect=AssertionError('network attempt')) as net, mock.patch.object(l,'AUTH',AUDIT/'fixtures.json'):
        g=l.Guard()
        g.db=sqlite3.connect(':memory:',isolation_level=None,check_same_thread=False)
        g.db.row_factory=sqlite3.Row;g.db.executescript(l.DDL)
        def mockmeter(x):
            return dict(idx=0,high=D(0),held=D(g.local()[3])/1000000,accrual=D('.1'),ok=True)
        g.read_meter=mockmeter
        fail('unknown P17',lambda:g.allowed(dict(q,id='P17'),'prefix',1))
        fail('substituted goal',lambda:g.allowed(dict(q,goal='False'),'prefix',1))
        fail('premature suffix',lambda:g.allowed(q,'off0',3))
        fail('prefix round 3',lambda:g.allowed(q,'prefix',3))
        fail('wrong statement',lambda:l.reserve(q,1,1,fixed_request(QS['P02'],1,1,blank(),[],[],OPTIONS)[0]))
        fail('settings drift',lambda:l.reserve(q,1,1,dict(req[0],temperature=1.0)))
        fail('empty permit',lambda:l.dispatch(g,None,req[0]))
        g.read_meter=lambda _:dict(mockmeter(''),high=D('38.75'),accrual=D('38.85'))
        fail('41 gate including proposed batch',lambda:g.allocate(q,'prefix',1,req))
        g.read_meter=lambda _:dict(mockmeter(''),high=D('41'),accrual=D('41.1'))
        fail('cash gate',lambda:g.allocate(q,'prefix',1,req))
        g.read_meter=mockmeter
        def wave(p):
            t=QS[p];rs=[fixed_request(t,1,i,blank(),[],[],OPTIONS)[0] for i in SEATS]
            return g.allocate(t,'prefix',1,rs)
        with ThreadPoolExecutor(3) as pool:waves=list(pool.map(wave,list(QS)[:3]))
        require(g.local()[3]==6600000,'parallel reservation')
        fail('fourth lane over cap',lambda:wave('P04'))
        x=waves[0][2][1]
        sid=g.claim(x,req[0])
        fail('same ticket twice',lambda:g.claim(x,req[0]))
        fail('another payload',lambda:g.claim(waves[0][2][2],req[0]))
        require(not net.called,'network reached')
        g.nets.shutdown();g.db.close()
    require(parse('PROOF\nexact True.intro\nPROOF\n')['proof']=='','last empty PROOF')
    require(parse('PROOF\nfail\nPROOF: by rfl')['proof']=='rfl','last PROOF')
    require(len(choose(list(QS)))==8 and choose(list(QS)[:10])==list(QS)[:10],'enrollment')
    for n in range(11):
        plan=allocation(list(QS)[:n]);cnt=Counter(tuple(v['half']) for v in plan.values())
        require(all(n//6<=cnt[a]<=(n+5)//6 for a in itertools.combinations(SEATS,2)),'pair balance')
    put(AUDIT/'guard_tests.json',dict(rejected=report,reserved12='6.60',network=0,parser_cases=2,schedule_sizes=list(range(11))))
    print('offline guard pass',len(report))
if __name__=='__main__':run()
