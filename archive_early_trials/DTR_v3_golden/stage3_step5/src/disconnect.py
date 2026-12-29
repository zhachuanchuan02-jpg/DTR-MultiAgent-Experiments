"""Strict no-model reconciliation for a final open batch. No credentials at import."""
import contextlib,json,os,sqlite3,time,shutil
from common import ROOT,D,read,put,require,fhash,canonical,sha,utctime
from transport import K,COUNTS,tokens,transient,rejected,recovery_gate

LABELS=('disconnect.confirm1','disconnect.confirm2')
def same_pair(a,b):
    return (a['label'],b['label'])==LABELS and all(a[k]==b[k] for k in (*COUNTS,'used','currency','summary_total'))
def fingerprint(db):
    require(db.execute('pragma integrity_check').fetchone()[0]=='ok' and not db.execute('pragma foreign_key_check').fetchall(),'corrupt ledger')
    return sha({t:[tuple(r) for r in db.execute('select * from '+t+' order by 1')] for t in ('seats','batches','meters','usage')})
def expected(base,db):
    from ledger import recorded
    seats,m,b=recorded(db,base)
    require(m and b and m[0]==read(base/'baseline.json') and [x['seq']for x in m]==list(range(1,len(m)+1)),'baseline or meter drift')
    last=b[-1]
    require(last['post'] is None and all(y['post'] is not None for y in b[:-1]) and last['pre']==len(m),'not one unmetered tail')
    require([r['id'] for r in seats if r['batch']==last['id']]==last['slots'] and 1<=len(last['slots'])<=12,'tail slots')
    for sub in ('request','answer'):
        require({p.name for p in (base/sub).glob('*.json')}=={str(x['id'])+'.json' for x in seats},'orphan receipt')
    u=db.execute('select * from usage order by id').fetchall()
    require(len(u)==len(seats),'usage coverage')
    known=[0]*5;ok=bad=optional=0;unresolved=[];won=set();attempts={}
    def match(v):
        require(v['currency']=='CNY' and v['summary_total']==m[0]['summary_total'] and
                all(type(v[k])==int and v[k]>=m[0][k] for k in COUNTS),'counter fields')
        delta={k:v[k]-m[0][k]for k in COUNTS}
        require(tuple(known)==tuple(delta[k]for k in K) and delta['success_calls']==ok and
                0<=bad-delta['failed_calls']<=optional and delta['total_calls']==ok+delta['failed_calls'],'unknown delivery')
    for sid,(s,usage) in enumerate(zip(seats,u),1):
        if sid==last['slots'][0]:match(m[-1])
        k=s['p'],s['arm'],s['r'],s['i'];a=json.loads(s['answer']);attempts[k]=attempts.get(k,0)+1
        require(sid==s['id'] and k not in won and 1<=s['attempt']==attempts[k]<=7 and a['request_sha']==s['reqsha'],'seat identity')
        vec=(0,)*5
        if s['status']=='ok':
            require(a['valid'] is True and a['http']==200 and a['model']=='step-5','invalid successful receipt')
            won.add(k);ok+=1;vec=tokens(a['usage']);known=[x+y for x,y in zip(known,vec)]
        else:
            if s['status']=='unknown':
                require(sid in last['slots'] and transient(a),'not a transient disconnect')
                unresolved.append(sid)
            else:
                require(s['status']=='failed' and (rejected(a) or transient(a)),'not a retryable failure')
                if transient(a):
                    post=b[s['batch']-1]['post']
                    require(post and post>=2 and same_pair(m[post-2],m[post-1]),'unconfirmed historical disconnect')
            bad+=1;optional+=int(a['http'] in (0,429))
        require(tuple(usage)==(sid,*vec,a['local_input'],a['local_output'],a['latency_s'],s['attempt']-1,a['http']),'usage receipt drift')
    require(unresolved and not any(x['units'] is not None for x in seats),'no unresolved deliveries or already settled')
    require(D(m[0]['summary_total'])-D(m[0]['used'])>=900,'budget stop')
    high=max(D(x['used']) for x in m)-D(m[0]['used'])
    require(high<800 and D(last['exposure'])<800,'budget stop')
    wave=[json.loads(r['answer'])for r in seats if r['batch']==last['id']]
    return dict(wave_bad=sum(not a['valid'] for a in wave),wave_optional=sum(a['http'] in (429,0) for a in wave),batch=last['id'],pre=last['pre'],ids=unresolved,success=ok,counts=known,failed=bad,optional=optional,base=m[0],
        previous=m[-1],n=len(seats),high=str(high),db=fingerprint(db))
def inspect(base):
    """No SQLite journal creation, no writer, no network, no marker change."""
    from ledger import sqlitefile
    stop=recovery_gate(base)
    require(base.resolve()==base and ROOT in base.parents,'scope')
    path=base/'run.sqlite'
    require(path.is_file() and not path.is_symlink() and not (base/'run.sqlite-journal').exists(),'incomplete ledger')
    wal=base/'run.sqlite-wal'
    require(not wal.exists() or wal.stat().st_size==0,'uncheckpointed ledger')
    with contextlib.closing(sqlitefile(path)) as db:
        db.row_factory=sqlite3.Row
        info=expected(base,db)
    image=base/'backup'/f"{info['batch']:06}.sqlite"
    meta=read(image.with_suffix('.json'))
    require(not image.is_symlink() and meta==dict(batch=info['batch'],meter=info['pre'],checked=True,sha=fhash(image),n=info['n']),'unverified backup')
    with contextlib.closing(sqlitefile(image)) as clone:require(fingerprint(clone)==info['db'],'snapshot mismatch')
    return dict(info,stop=stop,backup=meta['sha'])
def align(io,info,guard):
    """Two separated snapshots, zero tolerance even for one counter; no seat writes."""
    start=info['base'];out=[]
    for label,pause in zip(LABELS,(12,30)):
        if io.live:time.sleep(pause)
        guard()
        try:v=io.meter()
        except Exception:
            if io.stop.is_set():raise RuntimeError('meter HTTP 403') from None
            raise
        guard()
        v=dict(v,label=label,seq=info['pre']+1+len(out))
        require(v['currency']=='CNY' and v['summary_total']==start['summary_total'] and
                all(type(v[k])==int and v[k]>=info['previous'][k] for k in COUNTS),'unknown delivery')
        delta={k:v[k]-start[k] for k in COUNTS}
        require([delta[k]for k in K]==info['counts'] and delta['success_calls']==info['success'] and
                delta['total_calls']==delta['success_calls']+delta['failed_calls'] and
                0<=info['failed']-delta['failed_calls']<=info['optional'],'unknown delivery')
        missing=info['wave_bad']-(v['failed_calls']-info['previous']['failed_calls'])
        require(0<=missing<=info['wave_optional'],'unknown delivery')
        require(D(v['used']).is_finite() and D(start['used'])<=D(v['used'])<=D(v['summary_total']),'unknown delivery')
        amount=D(v['used'])-D(start['used'])
        require(amount<900,'hard budget');require(amount<800,'budget stop')
        out.append(v)
    require(same_pair(*out),'unknown delivery')
    return out
def commit(db,info,values):
    # Status change, both readings and post are a single transaction. Usage is untouched.
    with db:
        db.execute('begin immediate')
        require(info['db']==fingerprint(db) and same_pair(*values),'reconciliation drift')
        for m in values:db.execute('insert into meters values(?,?)',(m['seq'],canonical(m)))
        for sid in info['ids']:
            require(db.execute("update seats set status='failed' where id=? and batch=? and status='unknown'",(sid,info['batch'])).rowcount==1,'seat changed')
        require(db.execute('update batches set post=? where id=? and post is null',(values[-1]['seq'],info['batch'])).rowcount==1,'batch changed')
def recover(base,io):
    """Run under a fresh exclusive lock before starting any Lean or chat calls."""
    from ledger import exclusive
    require((base==ROOT/'live' and io.live and io.meter_only) or (ROOT/'offline' in base.parents and not io.live),'meter run boundary')
    with exclusive(base):
        info=inspect(base)
        def gate():require(recovery_gate(base)==info['stop'],'stop changed')
        try:pair=align(io,info,gate)
        except Exception as e:
            # Preserve the original unknown marker. A rejected recovery cannot
            # silently fall through on a later invocation.
            if str(e) in ('meter HTTP 403','hard budget','budget stop'):
                put(base/'RECONCILIATION_BLOCKED',dict(reason=str(e),utc=utctime()),locked=True)
            raise
        require(inspect(base)==info,'checkpoint changed')
        archive=base/'reconciliation'/str(info['batch']);archive.mkdir(exist_ok=True,parents=True)
        image=base/'backup'/f"{info['batch']:06}.sqlite"
        for f in (image,image.with_suffix('.json'),base/'DISPATCH_STOPPED'):
            dest=archive/f.name
            if not dest.exists():shutil.copyfile(f,dest)
            require(fhash(dest)==fhash(f),'checkpoint copy')
        with contextlib.closing(sqlite3.connect((base/'run.sqlite').as_uri()+'?mode=rw',uri=True)) as db:
            db.execute('PRAGMA synchronous=FULL');db.execute('PRAGMA fullfsync=ON')
            gate();commit(db,info,pair)
        put(archive/'confirmed.json',dict(seats=info['ids'],previous=info['db'],readings=pair),locked=True)
        gate()
        (base/'DISPATCH_STOPPED').unlink()
        return info['ids']
