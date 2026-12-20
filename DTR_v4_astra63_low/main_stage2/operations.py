"""Two reductions for the L4 resource and audit panels."""
from common import *
from collections import Counter,defaultdict

def operations_a(e,cost,results):
    traffic=[]
    delayed={k:t for k,t,_ in cost['backoff']}
    for item in cost['traffic']:
        key=item['k']
        row=e.ledger.receipts[key]
        req=e.ledger.requests[key]
        traffic.append([row['network_started'],row['ended'],item['kind'],item['status'],item['cap'],
            item['lean'],item['queued'],delayed.get(key,0),item['mode'],item['wave']])
    windows=[];sample_limits=[]
    for x in e.samples:
        policy=LIMITS
        if x['mode']=='wave1':
            if x['segment']<=e.plan.get('expansion',{}).get('prior_segments',0):policy=ORIGINAL_LIMITS
            elif x['segment']<e.plan.get('wave1_budget_from_segment',1):policy=EXPANSION_LIMITS
        from quota import limits
        if x['mode']=='wave2' and x['sample']['resets_at']==PREVIOUS_RESET and x['segment']<e.plan.get('old98_from_segment',1):
            sample_limits.append([90,90])
        else:sample_limits.append(limits('wave2',x['sample']) if x['mode']=='wave2' else policy[x['mode']])
        r=x['sample']
        windows.append([r['utc'],r['resets_at'],r['used_percent'],x['baseline']['used_percent'],
            x['mode'],x['phase'],x['stop'],x['committed']])
    errors=Counter();trunc=Counter()
    for k,x in e.ledger.checks.items():
        if e.ledger.requests[k]['identity']['meta']['kind']!='seat':continue
        row=x['body']['item'][0]
        errors[row['full_class']]+=1
        trunc[str(row['truncated'])]+=1
    books={x:dict(cost['ledgers'][x]) for x in ('formal','physical','auxiliary','extra')}
    screened=e.b['body']
    return dict(traffic=traffic,samples=windows,sample_limits=sample_limits,errors=dict(errors),truncation=dict(trunc),books=books,
        verified=results['rechecked'],population=results['population'],peak=cost['peak'],
        clearances=screened['role_clearances'],limits=LIMITS)

def operations_b(s,entries,plan):
    events=[];timeline=[];errors=Counter();trunc=Counter()
    book={k:Counter() for k in ('formal','physical','auxiliary','extra')}
    contenders=[]
    for path in s.files('calls/*/receipt.json'):
        r=s.get(path)
        loc=Path(path).parent
        a=s.get(loc/'request.json')
        contenders.append((a['started'],r,a,loc))
    streak=0
    contenders.sort(key=lambda x:x[0])
    for _,r,a,folder in contenders:
        tag=a['identity']['meta']['kind']
        group='auxiliary' if tag!='seat' else ('formal' if r['ok'] else 'extra')
        qsize=None
        if s.has(folder/'check.json'):
            check=s.get(folder/'check.json')['body']
            qsize=check['backlog']
        for label in ['physical',group]:
            book[label]['attempts']+=1
            if r['usage'] is None:book[label]['unknown']+=1
            else:book[label].update(r['usage'])
        timeline.append((r['network_started'],1))
        timeline.append((r['ended'],-1))
        events.append([r['network_started'],r['ended'],tag,r['status'],a['cap'],qsize,
            a['queue_seconds'],0,a['mode'],a['policy']['phase']])
    for j in sorted(range(len(events)),key=lambda j:events[j][1]):
        _,r,a,_=contenders[j]
        if r['throttle']:
            streak+=1
            x=15*2**min(2,max(streak-1,a['identity']['attempt']))
            events[j][7]=max(x+int(H('cooldown',r['key'])[:4],16)*2/65535,r['retry_after'])
        else:streak=0
    for v in book.values():
        if not v['unknown']:
            for k in FIELDS:v.setdefault(k,0)
    current=peak=0
    for _,inc in sorted(timeline):
        current+=inc
        peak=max(peak,current)
    samples=[];sample_limits=[]
    for path in s.files('quota/samples/*.json'):
        turn=s.get(path)['body']
        pair={'wave1':[43,68],'wave2':([90,90] if turn['segment']<plan.get('old98_from_segment',1) else [98,98]) if turn['sample']['resets_at']==PREVIOUS_RESET else [50,65],'all':[70,80]}[turn['mode']]
        if turn['mode']=='wave1' and turn['segment']<plan.get('wave1_budget_from_segment',1):pair=[42,68]
        if turn['mode']=='wave1' and turn['segment']<=plan.get('expansion',{}).get('prior_segments',0):pair=[35,60]
        sample_limits.append(pair)
        x=turn['sample']
        samples.append([x['utc'],x['resets_at'],x['used_percent'],turn['baseline']['used_percent'],
                        turn['mode'],turn['phase'],turn['stop'],turn['committed']])
    population=Counter()
    for path in s.files('rounds/*.json'):
        rows=s.get(path)['body']['events']
        for r in rows:
            errors[r['full_class']]+=1
            trunc[str(r['truncated'])]+=1
            population['full']+=1
            if r['lemma'] is not None:population['lemma']+=1
    verified=Counter(v['kind'] for v in entries)
    role=defaultdict(lambda:[0,0,0,0])
    people={x['id']:x['roles'] for x in plan['index']}
    for user,slot in zip(s.get('locks/B.json')['body']['enrolled'],plan['slots']):
        for b in (['primary','repeat'] if user['repeat'] else ['primary']):
            for k in range(5):
                counts=role[b+str(k)]
                for i in slot['order'][:k]:
                    counts[people[user['id']][i-1]-1]+=1
    return dict(traffic=events,samples=samples,sample_limits=sample_limits,errors=errors,truncation=trunc,books=book,
        verified=verified,population=population,peak=peak,clearances=role,limits=LIMITS)
