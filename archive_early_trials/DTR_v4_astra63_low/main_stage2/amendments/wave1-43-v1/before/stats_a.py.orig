"""Route A: immutable JSONL, newly checked positives, direct paired arrays."""
from stats_format import *
from collections import Counter,defaultdict
from replay import parse_again
from protocol import tactics,errsig
from events import usage
import itertools

def extract(e,clean):
    result=[]
    for k in e.ledger.order:
        req=e.ledger.requests[k];m=req['identity']['meta']
        if m['kind']!='seat' or not e.ledger.receipts[k]['ok']:continue
        stream=[strict_load(b) for b in e.s.raw('calls/'+k+'/events.jsonl').splitlines()]
        message=[x['item']['text'] for x in stream if x['type']=='item.completed' and x['item']['type']=='agent_message'][-1]
        d=parse_again(message)
        proof=clean.get(k,{})
        verified=bool(proof.get('full',{}).get('ok'))
        fact=bool(proof.get('lemma',{}).get('ok'))
        refs={}
        for typ in ('full','lemma'):
            v=proof.get(typ)
            if v and v['ok']:
                refs[typ]=dict(semantic=v['semantic'],lexical=v['lexical'],graph={
                    'L'+x['name'][8:]:['L'+t[8:] for t in x['deps']] for x in v['proofs'] if x['name'].startswith('DtrLemma')})
        check=e.ledger.checks[k]['body']
        action=[re.sub(r'\s+',' ',d[f].strip()) for f in ('fact','justify','proof')]
        stored=check['item'][0]
        result.append(dict(q=m['question'],b=m['block'],a=m['arm'],r=m['round'],i=m['seat'],role=m['role'],
            win=int(verified),fact=int(fact),usage=usage(stream[-1]['usage']),truncated=e.ledger.receipts[k]['truncated'],
            visible=m['visible'],peers=m['new_peers'],public=m['public'],refs=refs,
            retained=bool(fact and not stored['quarantined']),script=bool(d['proof']),
            shared=bool(fact and m['round'] in (2,3,4) and set(proof['lemma']['direct'])<=set(m['public']) and not stored['quarantined']),
            fact_norm=sha(''.join(d['fact'].split())) if fact else None,
            action=sha(action) if any(action) else None,tactics=tactics(d['proof']),
            error=errsig(stored['full'].get('error'),d['proof']),
            started=check_start(e,k),verified_at=check['verified_at']))
    result.sort(key=lambda x:(x['q'],x['b'],x['a'],x['r'],x['i']))
    return result

def check_start(e,k):return e.ledger.receipts[k]['network_started']

def rate(a,b):return F(a,b) if b else None

def cell(a,b):
    n=len(a)
    ct=Counter(str(x)+str(y) for x,y in zip(a,b))
    rescue=ct['10'];lose=ct['01'];m=rescue+lose
    return dict(cells=[ct[k] for k in ('00','01','10','11')],b=rescue,d=lose,m=m,n=n,effect=F(rescue-lose,n),
        p=F(sum(math.comb(m,j) for j in range(rescue,m+1)),2**m) if m else F(1))

def intersection(c0,c4):
    p=max(c0['p'],c4['p'])
    return dict(p=p,passed=p<=F(1,20) and all(c['b']>c['d'] for c in (c0,c4)))

def holm(raw):
    adjusted={};last=F(0)
    for j,k in enumerate(sorted(raw,key=lambda k:(raw[k],k))):
        last=min(F(1),max(last,(len(raw)-j)*raw[k]))
        adjusted[k]=last
    return adjusted

def interval(vals):
    v=sorted(vals)
    return [v[(len(v)+39)//40-1],v[(39*len(v)+39)//40-1]]

def paired_boot(rows,arm_cost,B):
    n=len(rows)
    layers=[[j for j,x in enumerate(rows) if x['domain']==d] for d in DOM]
    names=['on'+str(x)+'-on'+str(y) for x in (1,2,3) for y in (0,4)]
    diffs=names+['off'+s[2:].replace('on','off') for s in names]+['on'+str(j)+'-off'+str(j) for j in range(5)]
    vectors={a:[x['y'][j] for x in rows] for j,a in enumerate(ARMS)}
    effects={x:[v-u for v,u in zip(vectors[a],vectors[b])] for x in diffs for a,b in [x.split('-')]}
    gamma={str(k)+str(j):[v-u for v,u in zip(effects[f'on{k}-off{k}'],effects[f'on{j}-off{j}'])]
           for k in (1,2,3) for j in (0,4)}
    raw={**vectors,**effects,**gamma}
    dist={k:[] for k in raw}
    eff={k:[] for k in arm_cost}
    fingerprint=hashlib.sha256()
    for t in range(B):
        sample=[layer[int(H('bootstrap',t,d,j),16)%len(layer)] for layer,d in zip(layers,DOM) for j in range(len(layer))]
        fingerprint.update(bytes([rows[j]['slot'] for j in sample]))
        sums={k:sum(vec[j] for j in sample) for k,vec in raw.items()}
        for k,v in sums.items():dist[k].append(v)
        for k,costs in arm_cost.items():
            wins=sums[k.split('/')[0]]
            eff[k].append((100000*wins,sum(costs[j] for j in sample)))
    ci={k:[F(j,n) for j in interval(values)] for k,values in dist.items()}
    efficiency={}
    for tag,pairs in eff.items():
        pairs.sort(key=lambda x:x[0]/x[1])
        efficiency[tag]=[F(*pairs[math.ceil(B*v/40)-1]) for v in (1,39)]
    tests={}
    for key,vec in gamma.items():
        actual=sum(vec)
        deg=len(set(vec))<2 or len(set(dist[key]))<2
        p=F(1) if deg else F(1+sum(abs(x-actual)>=abs(actual) for x in dist[key]),B+1)
        tests[key]=dict(estimate=F(actual,n),ci=ci[key],p=p,degenerate=deg,counts=[vec.count(x) for x in range(-2,3)])
    adj=holm({k:v['p'] for k,v in tests.items()})
    for k,t in tests.items():t.update(adjusted=adj[k],reject=adj[k]<=F(1,20) and not t['degenerate'])
    return fingerprint.hexdigest(),ci,efficiency,tests

def hit(seq,field,limit,method,path_prefix=()):
    """Unknown costs are resolved twice, conservatively and optimistically."""
    if limit is None:return [int(any(x['win'] for x in seq))]*2
    def one(fallback):
        def amount(x):
            c=x['usage'].get(field) if x.get('usage') else None
            return c if c is not None else fallback
        if method=='seat':
            if any(amount(x)>limit for x in path_prefix):return 0
            for j in range(0,len(seq),4):
                turn=seq[j:j+4]
                if any(x['win'] and amount(x)<=limit for x in turn):return 1
                if any(amount(x)>limit for x in turn):break
        else:
            total=sum(map(amount,path_prefix))
            step=4 if method=='round' else 1
            for j in range(0,len(seq),step):
                group=seq[j:j+step]
                total+=sum(map(amount,group))
                if total>limit:break
                if any(x['win'] for x in group):return 1
        return 0
    return [one(limit+1),one(0)]

def spend(seq):
    return Counter({k:sum(v['usage'][k] for v in seq) for k in FIELDS})

def paths(seq):
    pos=next((j for j,x in enumerate(seq) if x['win']),11)
    first=min((x['verified_at'] for x in seq if x['win']),default=None)
    return dict(full=seq,round=seq[:(pos//4+1)*4],serial=seq[:pos+1],
        dispatched=[x for x in seq if first is None or x['started']<=first])

def costs(arms,pre,plan):
    n=len(pre)
    trunc={};eff={};saving={};bootstrap={}
    for arm,suffixes in arms.items():
        wins=sum(any(r['win'] for r in seq) for seq in suffixes)
        for path in ('suffix','deployment'):
            tag=arm+'/'+path
            prefixes=[[] for _ in pre] if path=='suffix' else pre
            plans=[paths(seq) for seq in suffixes]
            tally={}
            for method in ('full','round','serial','dispatched'):
                cum=[v for pref,choice in zip(prefixes,plans) for v in pref+choice[method]]
                tally[method]=dict(seats=len(cum),**spend(cum))
            for m,v in tally.items():
                v['saved_seats']=tally['full']['seats']-v['seats']
                for f in ('total_tokens','output_tokens'):
                    v['save_'+f]=1-F(v[f],tally['full'][f])
            saving[tag]=tally
            full=tally['full']
            eff[tag]=dict(wins=wins,cached=rate(full['cached_input_tokens'],full['input_tokens']),
                reasoning=rate(full['reasoning_output_tokens'],full['output_tokens']))
            for axis in ('output','total'):
                field=axis+'_tokens'
                bills=[sum(x['usage'][field] for x in lead+seq) for lead,seq in zip(prefixes,suffixes)]
                bootstrap[tag+'/'+axis]=bills
                eff[tag][axis]=dict(cost=sum(bills),per100k=F(100000*wins,sum(bills)),
                    quantiles=[sorted(bills)[(t*n+99)//100-1] for t in (25,50,75,90,95,100)])
                for method in ('seat','arm','round'):
                    grid=plan['statistics']['thresholds']['seat' if method=='seat' else 'arm'][axis]
                    cells=[]
                    for t in grid:
                        bounds=[hit(seq,field,t,method,pref) for pref,seq in zip(prefixes,suffixes)]
                        lo=sum(x for x,y in bounds);hi=sum(y for x,y in bounds)
                        cells.append(dict(limit=t,n=n,wins=lo if lo==hi else None,lo=lo,hi=hi,
                            unknown=hi-lo,rate=rate(lo,n) if lo==hi else None))
                    require(cells[-1]['wins']==wins,'unlimited mismatch '+arm)
                    trunc[tag+'/'+axis+'/'+method]=cells
    return trunc,eff,saving,bootstrap

def strategy_pair(left,right):
    a,b=left['tactics'],right['tactics']
    def eq(x,y):
        return F(int(x==y)) if x and y else None
    return dict(first=eq(a[0] if a else None,b[0] if b else None),
        jaccard=rate(len(set(a)&set(b)),len(set(a)|set(b))) if left.get('script',bool(left['action'])) and right.get('script',bool(right['action'])) else None,
        error=eq(left['error'],right['error']),action=eq(left['action'],right['action']))

def dependency(graph,initial):
    result=set(initial)
    more=list(result)
    while more:
        x=more.pop()
        for dep in graph.get(x,[]):
            if dep not in result:
                result.add(dep);more.append(dep)
    return result

def knowledge(A,r,pref):
    # One ballot per proof/FACT event. Intersect proof closures with what was visible.
    i=r['i']
    priv={f"L{x['r']}{i}":x['fact_norm'] for x in pref if x['retained'] and x['i']==i and not x['shared']}
    old={f"L2{x['i']}" for x in pref if x['r']==2 and x['shared']}
    visible=set(r['visible'])
    by={'private':set(priv),'C0':old,'new':{x for x in r['public'] if int(x[1])>=3}}
    for kind,pool in by.items():
        base=A[r['a']+'/'+kind]
        possible=pool&visible
        exp=set() if kind=='private' and i in r['clear'] else pool
        base['eligible']+=len(pool)
        base['expected']+=len(exp)
        base['visible']+=len(possible)
        base['violations']+=len(possible^exp)
        base['overlap']+=sum(ref[-1]==str(i) for ref in possible) if kind=='C0' else 0
        base['rederived']+=int(kind=='private' and i in r['clear'] and r['fact_norm'] in priv.values())
        lexical=set();used=set();closure=set()
        for label,info in r['refs'].items():
            direct=set(info['semantic'])
            trans=dependency(info['graph'],direct)
            lexical.update(info['lexical']);used.update(direct);closure.update(trans)
            base['proofs']+=1
            base['with_access']+=int(bool(possible))
            base['direct_proofs']+=int(bool(possible&direct))
            base['closure_proofs']+=int(bool(possible&trans))
        for field,refs in [('lexical',lexical),('direct',used),('closure',closure)]:
            base[field]+=len(possible&refs)

def mechanisms(rows,arms,prefixes,slots):
    spills={};roles=defaultdict(Counter);know=defaultdict(Counter)
    strategies=defaultdict(list)
    n=len(rows)
    for j,row in enumerate(rows):
        pre=prefixes[j]
        slot=slots[row['slot']-1]
        for a in ARMS:
            reset=slot['masks'][int(a[-1])]
            suffix=arms[a][j]
            for x in suffix:
                x=dict(x,clear=reset)
                status='reset' if x['i'] in reset else 'kept'
                label=f"{a}/{status}/{x['role']}"
                rc=roles[label];rc['n']+=1;rc['wins']+=x['win'];rc['cards']+=len(x['peers']);rc['facts']+=x['fact']
                rc['citing']+=int(any(set(info['semantic'])&set(x['public']) for info in x['refs'].values()))
                knowledge(know,x,pre)
                index=(x['r']-3)*4+x['i']-1
                prev=pre[4+index] if index<4 else suffix[index-4]
                strategies[f"{a}/{status}/{x['r']-1}-{x['r']}"].append(strategy_pair(prev,x))
    for k in range(1,5):
        for kind in ('reset','kept'):
            for label,allowed in [('all',{3,4,5}),('3',{3}),('4-5',{4,5})]:
                values={}
                for c in ('on','off'):
                    diffs=[]
                    for j,row in enumerate(rows):
                        reset=slots[row['slot']-1]['masks'][k]
                        seats=[i for i in SEATS if (i in reset)==(kind=='reset')]
                        def success(a,i):
                            return int(any(z['win'] for z in arms[a][j] if z['i']==i and z['r'] in allowed))
                        if seats:diffs.append(F(sum(success(c+str(k),i)-success(c+'0',i) for i in seats),len(seats)))
                    values[c]=rate(sum(diffs),len(diffs))
                values['contrast']=values['on']-values['off'] if values['on'] is not None else None
                values['n']=len(diffs)
                spills[f'{k}/{kind}/{label}']=values
    strategy={}
    for label,items in strategies.items():
        stat={}
        for f in ('first','jaccard','error','action'):
            vals=[x[f] for x in items if x[f] is not None]
            stat[f]=dict(n=len(vals),total=len(items),mean=rate(sum(vals),len(vals)))
        strategy[label]=stat
    for x in know.values():
        for field in ('proofs','with_access','direct_proofs','closure_proofs'):x.setdefault(field,0)
        x['retention']=rate(x['visible'],x['eligible'])
        x['use']=rate(x['closure'],x['visible'])
        x['proof_rate']=rate(x['closure_proofs'],x['proofs'])
    for r in roles.values():
        r['pass_rate']=rate(r['wins'],r['n'])
        r['card_positions_per_seat']=rate(r['cards'],r['n'])
        r['citation_rate']=rate(r['citing'],r['n'])
    return dict(strategy=strategy,spill=spills,knowledge=dict(know),roles=dict(roles))

def category_y(y):
    return 'dead' if not any(y) else ('all' if all(y) else 'mixed')

def repetitions(rows,repeat,B):
    selected=[x for x in rows if x['slot'] in repeat]
    detail=[];moves=Counter()
    for x in selected:
        y=x['y'];z=repeat[x['slot']]
        flips=[b-a for a,b in zip(y,z)]
        detail.append(dict(slot=x['slot'],wave=x['wave'],hamming=sum(map(abs,flips)),changes=flips))
        moves[category_y(y)+'>'+category_y(z)]+=1
    n=len(selected)
    rates={};boot=[[] for _ in range(12)]
    values=[[abs(z) for z in x['changes']]+[x['hamming'],int(not x['hamming'])] for x in detail]
    for t in range(B):
        ids=[int(H('repeat-bootstrap',t,j),16)%n for j in range(n)]
        for a in range(12):boot[a].append(sum(values[j][a] for j in ids))
    for j,a in enumerate(ARMS):
        v=[x['changes'][j] for x in detail]
        rates[a]=dict(gain=v.count(1),loss=v.count(-1),flip=F(sum(map(abs,v)),n),ci=[F(x,n) for x in interval(boot[j])])
    return dict(n=n,details=detail,moves=dict(moves),arms=rates,
        all_flip=F(sum(r['hamming'] for r in detail),n*10),complete_match=F(sum(r['hamming']==0 for r in detail),n),
        flip_ci=[F(x,10*n) for x in interval(boot[10])],match_ci=[F(x,n) for x in interval(boot[11])],
        wave={str(w):[sum(x['hamming'] for x in detail if x['wave']==w),10*sum(x['wave']==w for x in detail)] for w in (1,2)})

def summarize(data,p,B=20000):
    from plan import accrue
    seq=defaultdict(list)
    for x in data:seq[(x['q'],x['b'],x['a'])].append(x)
    available={q:any(r['win'] for r in v) for (q,b,a),v in seq.items() if b=='prefix'}
    done={}
    while True:
        ids,assigned,gaps=accrue(p['index'],p['slots'],done)
        if not ids:break
        done.update({q:available[q] for q in ids})
    require(done==available and not gaps and len(assigned)==72,'A selection')
    ix={r['id']:r for r in p['index']}
    rows=[];arms={a:[] for a in ARMS};pre=[];repeat={}
    by_source=Counter();incoming=Counter();lost=Counter()
    for q,solved in done.items():
        key=ix[q]['domain']+'/'+ix[q]['source']
        incoming[key]+=1
        if not solved:lost[key]+=1
    for s in p['slots']:
        q=assigned[s['slot']]
        require(not done[q] and len(seq[q,'prefix','prefix'])==8,'A prefix')
        pre.append(seq[q,'prefix','prefix'])
        by_source[ix[q]['domain']+'/'+ix[q]['source']]+=1
        for a in ARMS:
            require(len(seq[q,'primary',a])==12,'A arm '+a)
            arms[a].append(seq[q,'primary',a])
        y=[max(v['win'] for v in arms[a][-1]) for a in ARMS]
        rows.append(dict(slot=s['slot'],q=q,cohort=q[:3],domain=ix[q]['domain'],source=ix[q]['source'],wave=s['wave'],planned=s['domain'],
                strict=s['domain']==ix[q]['domain'],pair=s['pair'],repeat=s['repeat'],y=y,wins=sum(y)))
        if s['repeat']:
            require(all(len(seq[q,'repeat',a])==12 for a in ARMS),'A repeat')
            repeat[s['slot']]=[max(x['win'] for x in seq[q,'repeat',a]) for a in ARMS]
    n=len(rows)
    require(len(data)==len(done)*8+10080 and len(repeat)==12,'A seat denominator')
    trunc,eff,savings,expense=costs(arms,pre,p)
    digest,ci,effci,gamma=paired_boot(rows,expense,B)
    for label,intervals in effci.items():
        arm,path,axis=label.split('/')
        eff[arm+'/'+path][axis]['ci']=intervals
    vectors={a:[x['y'][j] for x in rows] for j,a in enumerate(ARMS)}
    fixed={}
    for a,group in arms.items():
        first=[next((v for v in x if v['win']),None) for x in group]
        fixed[a]=dict(wins=sum(vectors[a]),n=n,rate=F(sum(vectors[a]),n),ci=ci[a],
            cumulative=[sum(bool(v and v['r']<=t) for v in first) for t in (3,4,5)],
            first_round=[sum(bool(v and v['r']==t) for v in first) for t in (3,4,5)],
            first_seat=[sum(bool(v and v['i']==i) for v in first) for i in SEATS],
            seat_success=[sum(r['win'] for x in group for r in x if r['r']==t) for t in (3,4,5)])
    pairs={}
    for label in ci:
        if '-' in label:
            l,r=label.split('-');pairs[label]=dict(**cell(vectors[l],vectors[r]),ci=ci[label])
    flow={}
    for c in ('on','off'):
        for k in (1,2,3):
            chunks=defaultdict(list)
            for j,row in enumerate(rows):
                sig=''.join(str(vectors[c+str(m)][j]) for m in (0,k,4))
                chunks[sig].append(row['slot'])
            flow[c+str(k)]={f'{j:03b}':chunks[f'{j:03b}'] for j in range(8)}
    sens={}
    for field in ('wave','source','domain','strict','cohort'):
        for val in sorted(set(q[field] for q in rows)):
            group=[x['y'] for x in rows if x[field]==val]
            counts=list(map(sum,zip(*group)))
            sens[field+'/'+str(val)]=dict(n=len(group),wins=counts,delta=[F(counts[j]-counts[j+5],len(group)) for j in range(5)],
                primary=[F(counts[2]-counts[j],len(group)) for j in (0,4)])
    screen=dict(cohorts=Counter(q[:3] for q in done),S=len(done),N=n,screened=dict(incoming),unsolved=dict(lost),enrolled=dict(by_source),
        solved=sum(done.values()),deviations=sum(not x['strict'] for x in rows),screened_ids=list(done),
        candidate=Counter(x['domain']+'/'+x['source'] for x in p['index']))
    return dict(screen=screen,rows=rows,arms=fixed,histogram=[sum(x['wins']==j for x in rows) for j in range(11)],
        B=B,bootstrap_sha=digest,pairs=pairs,iut=intersection(pairs['on2-on0'],pairs['on2-on4']),
        gamma=gamma,flow=flow,sensitivity=sens,truncation=trunc,efficiency=eff,savings=savings,
        project={b:dict(spend([x for x in data if x['b']==b])) for b in ('prefix','primary','repeat')},
        repeat=repetitions(rows,repeat,B),**mechanisms(rows,arms,pre,p['slots']))
