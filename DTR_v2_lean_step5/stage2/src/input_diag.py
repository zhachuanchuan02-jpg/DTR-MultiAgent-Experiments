"""Compare observed first actions for identical inputs, not as a replacement for observed outcomes."""
from design import *
import team
from tables import write_csv
def compare(cases):
    results=[];counts=Counter()
    for v in cases:
        id=v['id']
        for t in ('','r'):
            if t and not (LOG/'runs'/id/'ron0.json').exists():continue
            data={a:read(LOG/'runs'/id/(t+a+'.json'))for a in ARMS}
            assert len({z['origin']for z in data.values()})==1
            for a in ('on1','on2','on3','off2'):
                g=a[:-1];res=data[a]['reset'];z=[];obs=[]
                for i in range(1,5):
                    matching=g+('4' if i in res else '0')
                    left=data[a]['events'][i-1::4];right=data[matching]['events'][i-1::4]
                    assert left[0]['req_sha']==right[0]['req_sha']
                    assert all(sha(read(STEP/id/(t+name)/f'1.{i}.json')['request'])==left[0]['req_sha'] for name in (a,matching))
                    r=dict(q=id,arm=t+a,seat=i,endpoint=t+matching,origin=data[a]['origin'])
                    for col,field in [('request','req_sha'),('action','action'),('response','reply_sha')]:
                        for j,(e,f)in enumerate(zip(left,right)):r[col+str(4+j)]=int(e[field]==f[field])
                    r['seat_same']=int(any(e['verified']for e in left)==any(e['verified']for e in right))
                    z.append(int(any(e['verified']for e in right)))
                    obs.append(int(any(e['verified']for e in left)))
                    results.append(r)
                if a=='off2':
                    counts[t+'teams']+=1;counts[t+'different']+=int(max(z)!=max(obs))
                    counts[t+'seats']+=4;counts[t+'different_seat']+=sum(x!=y for x,y in zip(z,obs))
                    counts[t+'equal_request4']+=sum(x['request4']for x in results[-4:])
                    counts[t+'equal_action4']+=sum(x['action4']for x in results[-4:])
                    counts[t+'equal_trajectory']+=sum(x['action4']*x['action5']*x['action6']for x in results[-4:])
            for k in '024':assert data['on'+k]['barriers'][0]['payload_sha']==data['off'+k]['barriers'][0]['payload_sha']
            assert all(data['on0']['events'][i]['req_sha']!=data['on4']['events'][i]['req_sha']for i in range(4))
    return results,dict(counts)
def run():
    vals,z=compare(read(D/'selected.json'))
    m=read(A/'statistics_b.json')['dist'];assert z['different_seat']==m['off2.path_discord']['num']and z['different']==m['off2.team_discord']['num']
    write_csv(A/'path_check.csv',vals)
    put(A/'path_check.json',dict(ok=True,matched=len(vals),summary=z))
if __name__=='__main__':run()
