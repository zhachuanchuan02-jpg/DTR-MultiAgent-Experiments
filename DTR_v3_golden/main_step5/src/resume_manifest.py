"""Read-only receipt coverage. No credentials, no network, no launch or reopening code."""
from common import *
BASE=ROOT/'checkpoint_22214'
def manifest():
    stop=read(BASE/'STOP_RECORD.json')
    require(stop==read(ROOT/'DISPATCH_STOPPED') and stop['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'not this checkpoint')
    require(fhash(LOG/'main.sqlite')==stop['ledger'] and fhash(DATA/'plan.json')==stop['plan'] and fhash(DATA/'selection.json')==stop['schedule'],'drift')
    conn=sqlite3.connect((LOG/'main.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    conn.row_factory=sqlite3.Row
    s=selection();pending=[];visited=set();existing={};failures=defaultdict(list);booking=Counter()
    for z in conn.execute("select s.id,s.p,s.arm,s.r,s.i,s.reqsha,s.response_sha,s.status,u.code from seats s join usage u using(id) order by s.id"):
        k=(z['p'],z['arm'],z['r'],z['i'])
        require(k not in existing,'tried after a successful response')
        if z['status']=='ok':existing[k]=(z['id'],z['reqsha'],z['response_sha'])
        else:
            require(z['status']=='failed','uncertain status')
            failures[k].append((z['id'],z['code'],z['reqsha']))
    ix=0
    for p,a in all_experiments():
        for r in ([1,2] if a=='prefix' else [3,4,5]):
            for i in S:
                ix+=1;k=(p,a,r,i);require(k not in visited,'slot duplicate');visited.add(k)
                if k in existing:continue
                require(phase(a)=='repeat' and p in s['repeated'] and a in s['allocation'][p]['repeat'],'outside repeat design')
                attempt=failures[k];status='http403' if attempt else 'not_started'
                require(all(t[1]==403 for t in attempt) and len(set(z[2] for z in attempt))<=1,'not a clean undelivered seat')
                v=s['allocation'][p];mask=v['mask_order'][:int(a[-1])]
                require(not (folder(p,a)/f'{r}.json').exists(),'committed seat missing')
                pending.append(dict(ordinal=ix,p=p,repeat_order=s['repeated'].index(p)+1,arm_order=v['repeat'].index(a)+1,
                    arm=a,r=r,seat=i,cleared=int(i in mask),status=status,previous_attempt_ids=' '.join(str(u[0]) for u in attempt),
                    request_sha_if_attempted=attempt[0][2] if attempt else '',frozen_sha=s['origins'][p]))
                booking[p]+=1
    require(len(visited)==22720 and len(existing)==22214 and ix==len(existing)+len(pending) and len(pending)==506,'effective scope')
    require(set(existing)<=visited and set(failures)<=visited and sum(t['status']=='http403' for t in pending)==6,'failed disposition')
    require(booking==dict(M147=100,M151=69,M153=97,M217=120,M293=120),'unaccounted outstanding slots')
    loc=BASE/'analysis/missing_seats.csv';table(loc,pending)
    receipts=sorted([list(k)+list(v) for k,v in existing.items()])
    put(BASE/'audit/resume_boundary.json',dict(status='DISPATCH_STOPPED',effective=22214,cohort_sha=sha(receipts),remaining=len(pending),
      attempt_ceiling=stop['attempts'],by_question=dict(booking),pending_hash=fhash(loc),source=fhash(Path(__file__)),pending_scope='repeat_only',stage3=0,paid=0),locked=True)
    print('remainder locked',len(pending),'attempted',sum(bool(v['previous_attempt_ids']) for v in pending),'old valid',len(receipts))
def reconcile(conn):
    # For the future final run only. The pause does not permit any model call.
    info=read(BASE/'audit/resume_boundary.json');lst=BASE/'analysis/missing_seats.csv'
    require(info['pending_hash']==fhash(lst) and info['source']==fhash(Path(__file__)),'resume scope hash')
    pre=[];extra={}
    for i,p,a,r,j,req,resp,flag in conn.execute('select id,p,arm,r,i,reqsha,response_sha,status from seats order by id'):
        if i<=info['attempt_ceiling']:
            if flag=='ok':pre.append([p,a,r,j,i,req,resp])
        else:
            k=p,a,r,j
            rec=extra.setdefault(k,dict(sha=req,n=0))
            require(req==rec['sha'] and rec['n']==0,'outside resume set or reissued paid seat')
            rec['n']+=int(flag=='ok')
    require(sha(sorted(pre))==info['cohort_sha'] and len(pre)==info['effective'],'changed history')
    target=csvrows(lst)
    require(len(extra)==len(target)==info['remaining'],'restoration incomplete')
    for rec in target:
        key=rec['p'],rec['arm'],int(rec['r']),int(rec['seat'])
        require(key in extra and extra[key]['n']==1 and (not rec['request_sha_if_attempted'] or rec['request_sha_if_attempted']==extra[key]['sha']),'missing or changed restored seat')
    return dict(previous=len(pre),new=len(extra),changed=0)
if __name__=='__main__':manifest()
