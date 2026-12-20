"""Independent integer reconstruction of posting windows and per-call allocations.
No calls.csv or windows.csv used as an input. Re-derive both from SQLite tables.
"""
from common import *
from fractions import Fraction
def reconstruct(db,closing=None):
    # Postings are 0.0001 yuan in this ledger. Work at 10^-12 to match raw unit weights.
    order=list(db.execute("""select s.id,u.prompt,u.cached,u.completion from usage u join seats s using(id)
                               where s.status='ok' order by s.end,s.id"""))
    w=[(p-c)*7026377+c*724626+o*18896265 for _,p,c,o in order]
    mass=[0]+list(accumulate(w));n=len(w)
    paid=defaultdict(int)
    last=0;knots=[]
    stats=list(db.execute("""select id,utc,used,json_extract(body,'$.success_calls') as successes,
                            json_extract(body,'$.total_tokens') as counttokens,json_extract(body,'$.total_calls') as attempts
                            from meters order by id"""))
    if closing:
        prev=stats[-1]
        for t in closing:
            require(t['idx']==len(stats)+1 and t['total_calls']==prev['attempts'] and t['success_calls']==prev['successes'] and t['total_tokens']==prev['counttokens'],'counters changed')
            stats.append(dict(id=t['idx'],utc=t['utc'],used=t['used'],successes=t['success_calls'],counttokens=t['total_tokens'],attempts=t['total_calls']))
    ending=[t[0] for t in db.execute("select end from seats where status='failed' and json_extract(answer,'$.failure')='IndexError'")]
    def amount(v):return int(D(v)*10**12)
    carry=max(amount(t['used']) for t in stats if t['attempts']==stats[0]['attempts'] and t['counttokens']==stats[0]['counttokens'])
    high=carry
    for t in stats:
        total=amount(t['used'])
        if total<=high:continue
        inc=total-high;high=total
        hi=min(n,t['successes']-stats[0]['successes']-sum(a<=t['utc'] for a in ending))
        if hi<=last:
            require(knots,'empty window')
            knots[-1].update(id=t['id'],amount=knots[-1]['amount']+inc)
            continue
        # Linear forward search, tie to earlier receipt. No use of A's bisection.
        j=last+1;target=total-carry
        while j<hi and abs(mass[j+1]-target)<abs(mass[j]-target):j+=1
        knots.append(dict(id=t['id'],first=last+1,last=j,amount=inc))
        last=j
    q=round(Fraction(mass[-1]-mass[last],100))
    windows=[dict(id=t['id'],first=t['first'],last=t['last'],inc=str(D(t['amount'])/10**12)) for t in knots]
    if last<n:knots.append(dict(id=0,first=last+1,last=n,amount=100*q))
    for t in knots:
        lo=t['first']-1;hi=t['last'];prior=0
        for j in range(lo,hi):
            u=round(Fraction(t['amount']*(mass[j+1]-mass[lo]),100*(mass[hi]-mass[lo])))
            paid[order[j][0]]=(u-prior if t['id'] else 0,u-prior)
            prior=u
        require(prior*100==t['amount'],'independent currency precision')
    require(len(paid)==n and 100*sum(v[0] for v in paid.values())==high-carry,'bad reconstructed settlement')
    return windows,dict(paid),q
def verify(db,path_a,path_b,closing=None):
    windows,paid,q=reconstruct(db,closing)
    table(path_b/'windows_sql.csv',windows)
    a=csvrows(path_a/'windows.csv')
    require(len(a)==len(windows) and all(tuple(D(x[k]) for k in ['id','first','last','inc'])==tuple(D(y[k]) for k in ['id','first','last','inc']) for x,y in zip(a,windows)),'allocation cuts differ')
    count=0
    for x in csvrows(path_a/'calls.csv'):
        obs=tuple(D(x[k])*10**10 for k in ('cash_cny','accrued_cny'))
        require(obs==paid.get(int(x['id']),(0,0)),'seat weight mismatch')
        count+=1
    return dict(windows=len(windows),effective=len(paid),attempts=count,pending=str(D(q)/10**10),differences=0)
