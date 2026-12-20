"""Offline SQLite escrow and four-seat barrier. This file has no model or network client.
Currency is stored as integer micro-yuan. Test IDs are synthetic.
"""
from pathlib import Path
from contextlib import contextmanager
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
import sqlite3, hashlib, json, threading
ROOT=Path(__file__).resolve().parents[1]
class Hold(Exception):
    pass
def require(ok,reason):
    if not ok: raise Hold(reason)

class Book:
    """Every primary attempt and retry is funded before the first wave is released."""
    def __init__(self,path):
        self.path=path
    @contextmanager
    def txn(self):
        c=sqlite3.connect(str(self.path),timeout=20,isolation_level=None)
        c.row_factory=sqlite3.Row
        c.execute("PRAGMA synchronous=FULL")
        c.execute("PRAGMA temp_store=MEMORY")
        c.execute("BEGIN IMMEDIATE")
        try:
            yield c
            c.commit()
        except BaseException:
            c.rollback()
            raise
        finally:c.close()
    def create(self,waves,lanes,money,cap,retries):
        waves=tuple(waves)
        require(len(set(waves))==len(waves)>0 and all(type(w)==str and w for w in waves),"wave names")
        require(all(type(v)==int for v in (lanes,money,cap,retries)) and lanes in (3,4) and cap>0 and retries>=0,"invalid units")
        require(money>=cap*(4*len(waves)+retries),"budget")
        digest=hashlib.sha256(json.dumps([waves,lanes,money,cap,retries],separators=(',',':')).encode()).hexdigest()
        with self.txn() as c:
            c.execute("CREATE TABLE budget(id INT PRIMARY KEY, digest TEXT, money INT, cap INT, retries INT, paused INT, lanes INT)")
            c.execute("INSERT INTO budget VALUES (1,?,?,?,?,0,?)",(digest,money,cap,retries,lanes))
            c.execute("CREATE TABLE waves(id TEXT PRIMARY KEY, lane INT, state TEXT)")
            c.executemany("INSERT INTO waves VALUES (?, NULL, 'WAIT')",[(w,) for w in waves])
            c.execute("CREATE UNIQUE INDEX exclusive ON waves(lane) WHERE state='ACTIVE'")
            c.execute("CREATE TABLE charges(w TEXT, seat INT, attempt INT, state TEXT, actual INT, PRIMARY KEY(w,seat,attempt))")
        return digest
    def _snapshot(self,c):
        d=dict(c.execute("SELECT * FROM budget WHERE id=1").fetchone())
        d['waves']=dict(c.execute("SELECT state,count(*) FROM waves GROUP BY state"))
        d['future']=4*d['waves'].get('WAIT',0)*d['cap']
        actual,unsettled=c.execute("SELECT coalesce(sum(actual),0),count(*)-count(actual) FROM charges").fetchone()
        d.update(spent=actual,held=unsettled*d['cap'],reserve=d['cap']*d['retries'])
        d['free']=d['money']-sum(d[k] for k in ['future','spent','held','reserve'])
        d['lanes_used']=dict(c.execute("SELECT lane,id FROM waves WHERE state='ACTIVE'"))
        return d
    def snapshot(self):
        with self.txn() as c:return self._snapshot(c)
    def _guard(self,c):
        d=self._snapshot(c)
        require(d['free']>=0 and not d['paused'],"frozen")
        return d
    def reserve(self,w,lane):
        with self.txn() as c:
            d=self._guard(c)
            require(type(lane)==int and 0<=lane<d['lanes'],"lane")
            row=c.execute("SELECT * FROM waves WHERE id=?",(w,)).fetchone()
            require(row is not None,"unplanned")
            if row['state']!='WAIT':
                require(row['lane']==lane,"owned")
                return False
            require(lane not in d['lanes_used'],"busy")
            c.execute("UPDATE waves SET state='ACTIVE',lane=? WHERE id=?",(lane,w))
            c.executemany("INSERT INTO charges VALUES (?,?,0,'RESERVED',NULL)",[(w,s) for s in range(1,5)])
            self._guard(c)
            return True
    @staticmethod
    def _charge(c,w,seat,attempt):
        row=c.execute("SELECT * FROM charges WHERE w=? AND seat=? AND attempt=?",(w,seat,attempt)).fetchone()
        require(row is not None,"no reservation")
        return row
    def issue(self,w,s,a=0):
        with self.txn() as c:
            self._guard(c)
            if self._charge(c,w,s,a)['state']!='RESERVED':return False
            c.execute("UPDATE charges SET state='SENT' WHERE w=? AND seat=? AND attempt=?",(w,s,a))
            return True
    def unknown(self,w,s,a=0):
        with self.txn() as c:
            require(self._charge(c,w,s,a)['state'] in ('SENT','UNKNOWN'),"not sent")
            c.execute("UPDATE charges SET state='UNKNOWN' WHERE w=? AND seat=? AND attempt=?",(w,s,a))
    def receipt(self,w,s,fee,good,a=0):
        """A verified final receipt only. Unknown attempts stay reserved until reconciliation."""
        require(type(fee)==int and fee>=0 and type(good)==bool,"invalid fee or response marker")
        state='OK' if good else 'FAILED'
        with self.txn() as c:
            r=self._charge(c,w,s,a)
            if r['actual'] is not None:
                require((r['actual'],r['state'])==(fee,state),"conflicting receipt")
                return False
            require(r['state'] in ('SENT','UNKNOWN'),"premature receipt")
            c.execute("UPDATE charges SET state=?,actual=? WHERE w=? AND seat=? AND attempt=?",(state,fee,w,s,a))
            # Never throw away a real charge. A provider cap violation freezes new issues.
            c.execute("UPDATE budget SET paused=1 WHERE cap<?",(fee,))
            if c.execute("SELECT count(*) FROM charges WHERE w=? AND state='OK'",(w,)).fetchone()[0]==4:
                c.execute("UPDATE waves SET state='DONE' WHERE id=?",(w,))
            return True
    def retry(self,w,s,a=0):
        with self.txn() as c:
            d=self._guard(c)
            require(self._charge(c,w,s,a)['state']=='FAILED',"not a confirmed failure")
            if c.execute("SELECT 1 FROM charges WHERE w=? AND seat=? AND attempt=?",(w,s,a+1)).fetchone():return False
            require(d['retries']>0,"retry budget")
            c.execute("UPDATE budget SET retries=retries-1")
            c.execute("INSERT INTO charges VALUES (?,?,?,'RESERVED',NULL)",(w,s,a+1))
            self._guard(c)
            return True

def tests():
    checks=[]
    def check(label,test):
        assert test,label
        checks.append(label)
    def blocked(label,fn):
        try:fn()
        except Hold as e:
            check(label,str(e)==label)
        else:raise AssertionError(label)
    with TemporaryDirectory(dir=ROOT/'offline/work') as d:
        b=Book(Path(d)/'dry.sqlite')
        cap=160000
        money=cap*(4*5+1)
        waves=['synthetic_'+str(i) for i in range(5)]
        blocked("budget",lambda:b.create(waves,4,money-1,cap,1))
        m=b.create(waves,4,money,cap,1)
        blocked("unplanned",lambda:b.reserve('other',0))
        check('four parallel waves',all(b.reserve(w,i) for i,w in enumerate(waves[:4])))
        check('16 seats held',b.snapshot()['held']==16*cap)
        blocked('busy',lambda:b.reserve(waves[4],0))
        blocked('owned',lambda:b.reserve(waves[0],1))
        gate=threading.Barrier(8)
        w=waves[0]
        def race(_):
            gate.wait()
            return b.issue(w,1)
        with ThreadPoolExecutor(8) as p:check('same seat races',sum(p.map(race,range(8)))==1)
        b.unknown(w,1)
        b=Book(b.path)
        check('restart holds',not b.issue(w,1) and b.snapshot()['held']==16*cap and b.snapshot()['digest']==m)
        blocked('not a confirmed failure',lambda:b.retry(w,1))
        for i in range(2,5):
            b.issue(w,i)
            b.receipt(w,i,120000,True)
        check('3 of 4 barrier',0 in b.snapshot()['lanes_used'])
        b.receipt(w,1,110000,False)
        check('late charge exactly once',not b.receipt(w,1,110000,False))
        blocked('conflicting receipt',lambda:b.receipt(w,1,0,True))
        check('one paid retry',b.retry(w,1) and not b.retry(w,1))
        b.issue(w,1,1)
        b.receipt(w,1,cap,True,1)
        check('release after four receipts',b.reserve(waves[-1],0))
        def finish(arg):
            i,seat=arg
            assert b.issue(waves[i],seat)
            assert b.receipt(waves[i],seat,cap,True)
        with ThreadPoolExecutor(4) as p:
            list(p.map(finish,((i,s) for i in range(1,5) for s in range(1,5))))
        snap=b.snapshot()
        check('full settlement',snap['waves']=={'DONE':5} and snap['spent']==120000*3+110000+cap*17 and snap['free']==170000)
        c=Book(Path(d)/'incident.sqlite')
        c.create(['one','two'],3,10*cap,cap,0)
        c.reserve('one',2)
        c.issue('one',1)
        c.receipt('one',1,cap,False)
        blocked('retry budget',lambda:c.retry('one',1))
        c.issue('one',2)
        c.receipt('one',2,cap+1,True)
        blocked('frozen',lambda:c.issue('one',3))
        check('overage retained',c.snapshot()['spent']==2*cap+1)
    return dict(simulation_only=True,network_clients=0,external_requests=0,checks=checks,final_ledger=snap)
if __name__=='__main__':
    result=tests()
    (ROOT/'audit/ledger_test.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(len(result['checks']),'offline invariants passed')
