"""One independent arm; immutable four-input barrier before any offer."""
from common import *
from events import identity
from protocol import start,request,process,snap,join

class Lane:
    def __init__(self,eng,q,block,arm,slot=None):
        self.eng=eng; self.s=eng.s; self.q=eng.qs[q]
        self.id=q; self.b=block; self.a=arm; self.slot=slot
        self.priv,self.old,self.board,self.origin,self.clear=start(self.q,block,arm,slot,eng.snaps.get(q) if slot else None)
        self.parent=self.origin
        self.history=[]
        self.active=set()
        self.ready=[]
        self.results={}
        self.reqs={}
        self.r=3 if slot else 1
        self.last=5 if slot else 2
        self.queued={}
        while self.r<=self.last and self.s.has(self.roundfile()):
            self.accept(check_sha(self.s.get(self.roundfile()),self.group()))
        if self.done:self.finish()

    @property
    def done(self):return self.r>self.last
    def group(self):return rid(self.id,self.b,self.a,self.r)
    def roundfile(self):return 'rounds/'+self.group()+'.json'
    def name(self,i):return key(self.id,self.b,self.a,self.r,i)

    def accept(self,z):
        require(z['parent']==self.parent and z['origin']==self.origin and
            rid(z['question'],z['block'],z['arm'],z['round'])==self.group(),'round link '+self.group())
        self.history.append(z)
        self.parent=sha(z)
        self.priv=z['private'];self.board=z['board']
        self.r+=1
        self.results={};self.reqs={};self.ready=[];self.queued={}

    def finish(self):
        if self.b=='prefix':
            x=snap(self.q,self.history)
            self.s.put('frozen/'+self.id+'.json',x)
            self.eng.snaps[self.id]=x

    def stage(self):
        while not self.done and not self.reqs:
            ids=self.slot['queues'][self.b]['seats'][str(self.r)] if self.slot else SEATS
            self.reqs={i:request(self.q,self.b,self.a,self.r,i,self.priv,self.old,self.board,
                self.origin,self.clear,self.parent,self.slot) for i in SEATS}
            k='state/barriers/'+self.group()+'.json'
            created=self.s.get(k)['prepared'] if self.s.has(k) else iso(self.eng.now())
            gate=dict(prepared=created,parent=self.parent,origin=self.origin,
                      order=list(ids),inputs={str(i):sha([x[0],x[1]]) for i,x in self.reqs.items()})
            self.s.put(k,gate)
            self.prepared=created
            for i in ids:
                name=self.name(i)
                self.queued[i]=self.eng.now()
                keys=self.eng.ledger.by_name.get(name,[])
                if keys:
                    last=keys[-1]
                    ident=self.intent(i,len(keys)-1)
                    require(self.eng.ledger.requests[last]['identity']==ident,'resume input mismatch '+last)
                    rc=self.eng.ledger.receipts[last]
                    if rc['ok']:
                        self.active.add(i)
                        if last in self.eng.ledger.checks:
                            self.collect(i,self.eng.ledger.checks[last])
                        else:
                            self.eng.verify(self,i,rc)
                        continue
                    require(rc['retryable'] and len(keys)<4,'unresolved attempt '+last)
                self.ready.append(i)
            if len(self.results)==4:
                self.commit()

    def intent(self,i,n):
        return identity(self.name(i),n,*self.reqs[i][:2],self.eng.plan_sha)

    def issue(self):
        i=self.ready.pop(0)
        self.active.add(i)
        n=len(self.eng.ledger.by_name.get(self.name(i),[]))
        require(n<4,'attempts exhausted '+self.name(i))
        return i,self.intent(i,n)

    def retry(self,i):
        self.active.remove(i)
        self.ready.append(i)
        self.queued[i]=self.eng.now()

    def verify_args(self,i,rc):
        return process,self.q,self.reqs[i],rc,self.priv[i-1],self.board[i-1] if self.board else None

    def collect(self,i,x):
        require(i in self.active and i not in self.results,'duplicate check '+self.name(i))
        self.active.remove(i)
        self.results[i]=x

    def commit(self):
        require(not self.active and not self.ready and len(self.results)==4,'premature commit '+self.group())
        items=[self.results[i]['body']['item'] for i in SEATS]
        checks=[self.results[i]['sha'] for i in SEATS]
        z=join(self.id,self.b,self.a,self.r,self.parent,self.origin,items,iso(self.eng.now()),self.prepared,checks)
        self.s.put(self.roundfile(),sealed(z))
        self.eng.committed+=4
        self.eng.batches_done[(self.id,self.b)]+=1
        self.eng.batches_done[self.b+'/'+self.a]+=4
        self.accept(z)
        if self.done:self.finish()
        self.eng.progress()

class Fair:
    def __init__(self,lanes):
        self.lanes=lanes
        self.questions=list(dict.fromkeys(lane.id for lane in lanes))
        self.groups={q:[l for l in lanes if l.id==q] for q in self.questions}
        self.turn=0
        self.arms=dict.fromkeys(self.questions,0)

    def pick(self,limit):
        qs=[q for q in self.questions if any(not l.done for l in self.groups[q])][:limit]
        for j in range(len(qs)):
            q=qs[self.turn%len(qs)]
            self.turn+=1
            ls=self.groups[q]
            for _ in range(len(ls)):
                l=ls[self.arms[q]%len(ls)]
                self.arms[q]+=1
                if l.ready:return l
        return None
