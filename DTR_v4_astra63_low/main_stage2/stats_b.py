"""Route B: read certified rounds, SQL groupings, frequency-weighted resampling."""
from stats_format import *
from independent_design import independent_enrollment
from collections import defaultdict,Counter
import sqlite3,itertools

def extract(s):
    rows=[]
    for path in s.files('rounds/*.json'):
        turn=check_sha(s.get(path),path)
        for row in turn['events']:
            ev=row['attempt']
            c=check_sha(s.get('calls/'+ev+'/check.json'),ev)
            rc=s.get('calls/'+ev+'/receipt.json')
            info={}
            for field in ['lemma','full']:
                proof=row.get(field)
                if not proof or not proof['ok']:continue
                g={}
                for item in proof['proofs']:
                    if item['name']!='DtrGoal':
                        g[item['name'].replace('DtrLemma','L')]=[a.replace('DtrLemma','L') for a in item['deps']]
                info[field]={'lexical':proof['lexical'],'semantic':proof['semantic'],'graph':g}
            rows.append({'q':turn['question'],'b':turn['block'],'a':turn['arm'],'r':turn['round'],'i':row['seat'],
                'role':row['role'],'win':int(row['full']['ok']),'fact':int('lemma' in info),'refs':info,
                'error':row['error'],'visible':row['visible'],'peers':row['new_peers'],'public':row['public_in'],
                'usage':row['usage'],'truncated':row['truncated'],'action':row['action'] if row['has_action'] else None,
                'fact_norm':sha(re.sub(r'\s+','',row['lemma_goal'])) if 'lemma' in info else None,
                'retained':bool('lemma' in info and not row['quarantined']),'script':row['attempted'],
                'shared':row['shared'],'tactics':row['tactics'],'started':rc['network_started'],'verified_at':c['verified_at']})
    return sorted(rows,key=lambda x:tuple(x[k] for k in ('q','b','a','r','i')))

def frac(num,den):
    if den==0:return None
    return F(num)/den

def table(xs,ys):
    ix=[2*i+j for i,j in zip(xs,ys)]
    counts=[ix.count(i) for i in range(4)]
    n=len(ix)
    d,b=counts[1:3]
    total=b+d
    numer=1
    term=1
    for r in range(1,d+1):
        term=term*(total-r+1)//r
        numer+=term
    return {'n':n,'cells':counts,'effect':frac(sum(xs)-sum(ys),n),'m':total,'b':b,'d':d,'p':F(numer,1<<total)}

def test_both(zero,four):
    p=zero['p'] if zero['p']>=four['p'] else four['p']
    return {'passed':min(zero['effect'],four['effect'])>0 and p*20<=1,'p':p}

def adjust(g):
    remain=len(g)
    largest=F(0)
    result={}
    for val,tag in sorted((v,k) for k,v in g.items()):
        largest=max(largest,val*remain)
        result[tag]=min(largest,F(1))
        remain-=1
    return result

def ranks(n):
    return (n-1)//40,(39*n-1)//40

def quant(values,den):
    x=sorted(values)
    return [frac(x[r],den) for r in ranks(len(values))]

def hashpos(args,n):
    return int.from_bytes(hashlib.sha256(args.encode('utf8')).digest(),'big')%n

def reweight(rows,costs,B):
    groups={d:sorted(r['slot'] for r in rows if r['domain']==d) for d in ('alg','num','dis','fun')}
    ids=[f'{c}{k}-{c}{j}' for k in (1,2,3) for c in ('on','off') for j in (0,4)]
    ids+=[f'on{k}-off{k}' for k in range(5)]
    gammas=[f'{k}{j}' for j in (4,0) for k in range(1,4)]
    n=len(rows)
    hist={label:[] for label in list(ARMS)+ids+gammas}
    unit={k:[] for k in costs}
    digest=hashlib.sha256()
    prefix='["'+VERSION+'","'+POOL+'","bootstrap",'
    for t in range(B):
        bag=[]
        for d,candidates in groups.items():
            stub=prefix+str(t)+',"'+d+'",'
            bag.extend(candidates[hashpos(stub+str(i)+']',len(candidates))] for i in range(len(candidates)))
        digest.update(bytearray(bag))
        w=Counter(x-1 for x in bag)
        counts=[0]*10
        for i,multiplicity in w.items():
            for j,bit in enumerate(rows[i]['y']):
                if bit:counts[j]+=multiplicity
        assoc=dict(zip(ARMS,counts))
        for name in ids:
            x,y=name.split('-')
            assoc[name]=assoc[x]-assoc[y]
        for a in gammas:
            k,j=map(int,a)
            assoc[a]=(counts[k]-counts[j])-(counts[5+k]-counts[5+j])
        for name in hist:hist[name].append(assoc[name])
        for label,bills in costs.items():
            charge=sum(bills[j]*m for j,m in w.items())
            unit[label].append((assoc[label.partition('/')[0]],charge))
    ci={k:quant(values,n) for k,values in hist.items()}
    eff={}
    for k,x in unit.items():
        v=sorted(x,key=lambda r:r[0]/r[1])
        eff[k]=[F(100000*v[r][0],v[r][1]) for r in ranks(B)]
    out={}
    for label in gammas:
        k,j=map(int,label)
        scores=[u[k]+u[5+j]-u[j]-u[5+k] for u in (x['y'] for x in rows)]
        total=sum(scores)
        sample=hist[label]
        constant=max(sample)==min(sample) or min(scores)==max(scores)
        extreme=B-sum(total-abs(total)<a<total+abs(total) for a in sample)
        out[label]={'estimate':frac(total,n),'ci':ci[label],'counts':[scores.count(x) for x in range(-2,3)],
                    'p':F(1) if constant else F(extreme+1,B+1),'degenerate':constant}
    adjusted=adjust({a:x['p'] for a,x in out.items()})
    for label,val in adjusted.items():
        out[label]['adjusted']=val
        out[label]['reject']=val*20<=1 and not out[label]['degenerate']
    return digest.hexdigest(),ci,eff,out

def budget_hits(rows,prefix,axis,granularity,budget):
    wins=[idx for idx,u in enumerate(rows) if u['win']]
    if not wins:return 0,0
    if budget is None:return 1,1
    low=high=0
    for index in wins:
        if granularity=='seat':
            parents=rows[:4*(index//4)]+[rows[index]]
        elif granularity=='round':parents=rows[:4*(index//4+1)]
        else:parents=rows[:index+1]
        bills=[x['usage'].get(axis) if x.get('usage') else None for x in prefix+parents]
        known=[x for x in bills if x is not None]
        possible=(max(known or [0]) if granularity=='seat' else sum(known))<=budget
        if possible:
            high=1
            if len(known)==len(bills):low=1
    return low,high

def tariffs(chains,thresholds):
    truncation={};rates={};discount={};costs={}
    for a in ARMS:
        for scenario in ('suffix','deployment'):
            tag=a+'/'+scenario
            obs=[(p if scenario=='deployment' else [],byarm[a]) for p,byarm in chains]
            n=len(obs)
            totals={key:Counter() for key in ('full','round','dispatched','serial')}
            wins=0
            for p,main in obs:
                passed=[row for row in main if row['win']]
                wins+=bool(passed)
                round_limit=min((t['r'] for t in passed),default=5)
                time_limit=min((t['verified_at'] for t in passed),default='z')
                first=min(((t['r'],t['i']) for t in passed),default=(5,4))
                for row in p+main:
                    def add(name):
                        totals[name].update(row['usage'])
                        totals[name]['seats']+=1
                    add('full')
                    if row['r']<=round_limit:add('round')
                    if row['started']<=time_limit:add('dispatched')
                    if (row['r'],row['i'])<=first:add('serial')
            f=totals['full']
            for z in totals.values():
                z['saved_seats']=f['seats']-z['seats']
                for name in ('total_tokens','output_tokens'):
                    z['save_'+name]=frac(f[name]-z[name],f[name])
            discount[tag]=totals
            rates[tag]={'wins':wins,'cached':frac(f['cached_input_tokens'],f['input_tokens']),
                        'reasoning':frac(f['reasoning_output_tokens'],f['output_tokens'])}
            for name in ('output','total'):
                field=name+'_tokens';label=tag+'/'+name
                amounts=[sum(r['usage'][field] for r in p+s) for p,s in obs]
                costs[label]=amounts
                rates[tag][name]={'cost':f[field],'per100k':frac(wins*100000,f[field]),
                    'quantiles':[sorted(amounts)[math.ceil(n*F(fracn,100))-1] for fracn in (25,50,75,90,95,100)]}
                for shape in ('seat','arm','round'):
                    collected=[]
                    for lim in thresholds[shape if shape!='round' else 'arm'][name]:
                        tuples=[budget_hits(v,p,field,shape,lim) for p,v in obs]
                        lows,highs=map(sum,zip(*tuples))
                        vals=lows if lows==highs else None
                        collected.append({'limit':lim,'n':n,'lo':lows,'hi':highs,'unknown':highs-lows,
                            'wins':vals,'rate':None if vals is None else frac(vals,n)})
                    require(collected[-1]['rate']==F(wins,n),'B unlimited')
                    truncation[label+'/'+shape]=collected
    return truncation,rates,discount,costs

def follow(graph,refs):
    a=set(refs)
    for _ in range(len(graph)+1):
        reached=a.union(*(graph.get(i,[]) for i in a))
        if reached==a:return a
        a=reached
    return a

def observables(chains,plan):
    n=len(chains)
    knowledge={};roles=defaultdict(Counter);strategies=defaultdict(lambda:defaultdict(list))
    diffs=defaultdict(list)
    for index,(pre,byarm) in enumerate(chains):
        order=plan['slots'][index]['order']
        per={(x['r'],x['i']):x for x in pre}
        for a in ARMS:
            k=int(a[-1]);clear=order[:k]
            track=byarm[a]
            reference=byarm[a[:-1]+'0']
            if k:
                for state,seats in [('reset',order[:k]),('kept',order[k:])]:
                    for name,rset in [('3',[3]),('4-5',[4,5]),('all',[3,4,5])]:
                        def solved(v):
                            return len({x['i'] for x in v if x['i'] in seats and x['r'] in rset and x['win']})
                        diffs[(k,state,name,a[:-1])].append(frac(solved(track)-solved(reference),len(seats)))
            history={**per,**{(x['r'],x['i']):x for x in track}}
            for row in track:
                i=row['i'];r=row['r']
                state='kept' if i not in clear else 'reset'
                role=roles['/'.join([a,state,str(row['role'])])]
                role.update({'n':1,'wins':row['win'],'facts':row['fact'],'cards':len(row['peers']),
                    'citing':int(any(t in row['public'] for proof in row['refs'].values() for t in proof['semantic']))})
                prev=history[r-1,i]
                bucket=strategies['/'.join([a,state,str(r-1)+'-'+str(r)])]
                for field in ('error','action'):
                    x,y=prev[field],row[field]
                    bucket[field].append(F(x==y) if x and y else None)
                tokens1,tokens2=prev['tactics'],row['tactics']
                bucket['first'].append(F(tokens1[0]==tokens2[0]) if tokens1 and tokens2 else None)
                s1=set(tokens1);s2=set(tokens2)
                bucket['jaccard'].append(frac(len(s1&s2),len(s1|s2)) if prev['script'] and row['script'] else None)
                possibilities={'C0':set(),'private':set(),'new':{ref for ref in row['public'] if ref[1] in ('3','4')}}
                private_goals=[]
                for item in pre:
                    if not item['retained']:continue
                    ref='L'+str(item['r'])+str(item['i'])
                    if item['shared']:possibilities['C0'].add(ref)
                    elif item['i']==i:
                        possibilities['private'].add(ref);private_goals.append(item['fact_norm'])
                for kind,pool in possibilities.items():
                    counts=knowledge.setdefault(a+'/'+kind,dict.fromkeys(
                        'eligible expected visible violations overlap rederived proofs with_access direct_proofs closure_proofs lexical direct closure'.split(),0))
                    denied=kind=='private' and i in clear
                    if denied and row['fact_norm'] in private_goals:counts['rederived']+=1
                    counts['eligible']+=len(pool)
                    valid={x for x in pool if x in row['visible']}
                    counts['visible']+=len(valid)
                    counts['expected']+=0 if denied else len(pool)
                    counts['violations']+=len(valid) if denied else len(pool-valid)
                    if kind=='C0' and 'L2'+str(i) in valid:counts['overlap']+=1
                    relations=[]
                    for proof in row['refs'].values():
                        rel={'direct':set(proof['semantic']),'lexical':set(proof['lexical']),
                             'closure':follow(proof['graph'],proof['semantic'])}
                        counts['proofs']+=1
                        counts['with_access']+=int(bool(valid))
                        counts['direct_proofs']+=int(not valid.isdisjoint(rel['direct']))
                        counts['closure_proofs']+=int(not valid.isdisjoint(rel['closure']))
                        relations.append(rel)
                    for field in ('lexical','direct','closure'):
                        counts[field]+=sum(any(x in rel[field] for rel in relations) for x in valid)
    for v in knowledge.values():
        v['proof_rate']=frac(v['closure_proofs'],v['proofs'])
        v['retention']=frac(v['visible'],v['eligible'])
        v['use']=frac(v['closure'],v['visible'])
    strat={}
    for name,fields in strategies.items():
        strat[name]={}
        for field,values in fields.items():
            valid=[v for v in values if v is not None]
            strat[name][field]=dict(n=len(valid),total=len(values),mean=frac(sum(valid),len(valid)))
    out={}
    for k,state,label,c in diffs:
        if c=='off':continue
        tag=f'{k}/{state}/{label}'
        if diffs[k,state,label,'on'][0] is None:out[tag]=dict(on=None,off=None,contrast=None,n=0)
        else:
            yes,no=(sum(diffs[k,state,label,b])/n for b in ('on','off'))
            out[tag]=dict(on=yes,off=no,contrast=yes-no,n=n)
    for item in roles.values():
        for key,field in [('wins','pass_rate'),('cards','card_positions_per_seat'),('citing','citation_rate')]:
            item[field]=frac(item[key],item['n'])
    return dict(strategy=strat,knowledge=knowledge,roles=roles,spill=out)

def repeat_stats(rows,redo,B):
    detail=[];moves=Counter();waves=defaultdict(lambda:[0,0])
    for slot in sorted(redo):
        row=rows[slot-1]
        main=row['y'];other=redo[slot]
        delta=[y-x for x,y in zip(main,other)]
        changes=sum(x!=0 for x in delta)
        detail.append({'slot':slot,'wave':row['wave'],'changes':delta,'hamming':changes})
        cats=['dead']+['mixed']*9+['all']
        moves[cats[sum(main)]+'>'+cats[sum(other)]]+=1
        waves[str(row['wave'])][0]+=changes
        waves[str(row['wave'])][1]+=10
    n=len(detail)
    matrix=[[int(z!=0) for z in d['changes']]+[d['hamming'],int(d['hamming']==0)] for d in detail]
    totals=list(map(sum,zip(*matrix)))
    distributions=[[] for _ in range(12)]
    for t in range(B):
        samples=[]
        for j in range(n):
            code=json.dumps([VERSION,POOL,'repeat-bootstrap',t,j],separators=(',',':'))
            samples.append(matrix[hashpos(code,n)])
        for col,distribution in zip(zip(*samples),distributions):distribution.append(sum(col))
    arms={}
    for j,arm in enumerate(ARMS):
        plus=sum(d['changes'][j]>0 for d in detail)
        arms[arm]=dict(gain=plus,loss=totals[j]-plus,flip=frac(totals[j],n),ci=quant(distributions[j],n))
    return {'n':n,'details':detail,'moves':moves,'arms':arms,'wave':waves,'all_flip':frac(totals[10],n*10),
        'complete_match':frac(totals[11],n),'flip_ci':quant(distributions[10],n*10),'match_ci':quant(distributions[11],n)}

def summarize(data,p,B=20000):
    con=sqlite3.connect(':memory:')
    con.execute('pragma temp_store=memory')
    con.execute('create table seats (q text,b text,a text,r int,i int,win int, idx int, primary key (q,b,a,r,i))')
    con.executemany('insert into seats values (?,?,?,?,?,?,?)',
        ((z['q'],z['b'],z['a'],z['r'],z['i'],z['win'],j) for j,z in enumerate(data)))
    wins={}
    for q,b,a,y,count in con.execute('select q,b,a,max(win),count(*) from seats group by q,b,a'):
        require(count==(8 if b=='prefix' else 12),'B wrong seat count')
        wins[q,b,a]=y
    prefix={q:bool(v) for (q,b,a),v in wins.items() if b=='prefix'}
    groups,assignment=independent_enrollment(p,prefix)
    info={x['id']:x for x in p['index']}
    def grab(q,b,a):
        return [data[x] for x, in con.execute('select idx from seats where q=? and b=? and a=? order by r,i',(q,b,a))]
    panel=[];chains=[];repeat={}
    for slot,q in sorted(assignment.items()):
        cell=p['slots'][slot-1]
        sub=info[q]
        y=[wins[q,'primary',arm] for arm in ARMS]
        panel.append(dict(q=q,cohort='V4X' if q.startswith('V4X') else 'V4M',slot=slot,domain=sub['domain'],planned=cell['domain'],pair=cell['pair'],wave=cell['wave'],
            source=sub['source'],strict=sub['domain']==cell['domain'],repeat=cell['repeat'],y=y,wins=sum(y)))
        if cell['repeat']:repeat[slot]=[wins[q,'repeat',a] for a in ARMS]
        chains.append((grab(q,'prefix','prefix'),{a:grab(q,'primary',a) for a in ARMS}))
    n=len(panel)
    require(len(data)==len(prefix)*8+10080 and n==72 and len(repeat)==12,'B population')
    arms={}
    for a in ARMS:
        first=list(con.execute("select min(r*10+i) from seats where b='primary' and a=? and win=1 group by q",(a,)))
        t=Counter(x//10 for x, in first);seats=Counter(x%10 for x, in first)
        counts=dict(con.execute("select r,sum(win) from seats where a=? and b='primary' group by r",(a,)))
        arms[a]={'n':n,'wins':len(first),'rate':frac(len(first),n),'first_seat':[seats[i] for i in range(1,5)],
            'first_round':[t[r] for r in range(3,6)],'cumulative':[t[3],t[3]+t[4],len(first)],
            'seat_success':[counts[r] for r in range(3,6)]}
    con.close()
    def cross(questions):
        return Counter(info[q]['domain']+'/'+info[q]['source'] for q in questions)
    screen={'cohorts':Counter('V4X' if k.startswith('V4X') else 'V4M' for k in prefix),'S':len(prefix),'N':n,'candidate':cross(info),'screened':cross(prefix),'unsolved':cross(q for q in prefix if not prefix[q]),
            'enrolled':cross(assignment.values()),'solved':sum(prefix.values()),'deviations':sum(x['planned']!=x['domain'] for x in panel),
            'screened_ids':[q for g in groups for q in g]}
    charges={b:Counter() for b in ['prefix','primary','repeat']}
    for r in data:charges[r['b']].update(r['usage'])
    censored,eff,saved,cost=tariffs(chains,p['statistics']['thresholds'])
    digest,ci,unit,interactions=reweight(panel,cost,B)
    for k,v in unit.items():
        tag,field=k.rsplit('/',1)
        eff[tag][field]['ci']=v
    for a,v in arms.items():v['ci']=ci[a]
    endpoints={};pairs={}
    columns=dict(zip(ARMS,zip(*(x['y'] for x in panel))))
    for name,limits in ci.items():
        if '-' not in name:continue
        a,b=name.split('-')
        pairs[name]={**table(columns[a],columns[b]),'ci':limits}
    for comm in ['off','on']:
        for j in (3,1,2):
            tag=comm+str(j)
            out={format(i,'03b'):[] for i in range(8)}
            for q,triple in enumerate(zip(columns[comm+'0'],columns[tag],columns[comm+'4']),1):
                bits=format(triple[0]*4+triple[1]*2+triple[2],'03b')
                out[bits].append(q)
            endpoints[tag]=out
    subgroups=defaultdict(list)
    for row in panel:
        for f in ('wave','domain','source','strict','cohort'):
            subgroups[f+'/'+str(row[f])].append(row['y'])
    sensitivity={}
    for name,group in subgroups.items():
        v=[sum(z) for z in zip(*group)]
        sensitivity[name]=dict(n=len(group),wins=v,delta=[frac(x-y,len(group)) for x,y in zip(v[:5],v[5:])],
            primary=[frac(v[2]-v[0],len(group)),frac(v[2]-v[4],len(group))])
    histogram=Counter(sum(x['y']) for x in panel)
    return dict(screen=screen,rows=panel,arms=arms,histogram=[histogram[i] for i in range(11)],B=B,
        bootstrap_sha=digest,pairs=pairs,iut=test_both(pairs['on2-on0'],pairs['on2-on4']),gamma=interactions,
        flow=endpoints,sensitivity=sensitivity,truncation=censored,efficiency=eff,savings=saved,project=charges,
        repeat=repeat_stats(panel,repeat,B),**observables(chains,p))
