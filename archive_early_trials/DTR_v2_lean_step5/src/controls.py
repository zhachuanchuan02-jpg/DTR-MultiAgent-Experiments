"""Plateau and placebo audits on the pre-registered three snapshots.
Outcomes are descriptive diagnostics, never substitutes for an actual arm.
"""
from evidence import *
from team import fork,fixed_request,blank,template
def compare_matched(a,b):
    assert len(a)==len(b)==12
    result=compare(a,b)
    pairs=list(zip(a,b))
    for span,n in [('entry',4),('all',12)]:
        t=pairs[:n]
        result[span+'_both']=sum(x['has_action'] and y['has_action'] for x,y in t)
        result[span+'_same_active']=sum(x['has_action'] and y['has_action'] and x['action']==y['action'] for x,y in t)
        result[span+'_same_empty']=sum(not x['has_action'] and not y['has_action'] for x,y in t)
        result[span+'_diff_active']=result[span+'_both']-result[span+'_same_active']
        result[span+'_same_raw']=sum(x['reply_sha']==y['reply_sha'] for x,y in t)
        result[span+'_same_prompt_active']=sum(x['has_action'] and y['has_action'] and x['req_sha']==y['req_sha'] for x,y in t)
    return result
def controls(partial=False):
    qs,runs=getruns();picks=read(ROOT/'data/inspection.json')
    res=[];initial=[];origins=[];checks={x['id']:x for x in read(ROOT/'analysis/invariants.json')}
    for q in qs:
        i=q['id'];snap=load_frozen(q);original=snap['body']
        require(sha(runs[i]['prefix']['events'])==original['events_sha'] and snap['sha']==runs[i]['prefix']['origin'],'prefix mismatch')
        if i not in picks:continue
        d={k:v['events'] for k,v in runs[i].items() if k!='prefix'}
        if len(d)!=7 and partial:continue
        require(len(d)==7 and not original['solved'],'missing arms')
        reset=mask2(q)
        for arm,es in d.items():
            priv,c0,digest,cfg=fork(q,arm)
            require(digest==runs[i][arm]['origin']==snap['sha'] and c0==original['c0'],'arm not frozen')
            require(len(es)==12 and cfg==original['config'],'arm size')
            origins.append(dict(id=i,arm=arm,sha=digest,config_sha=sha(cfg),board_sha=sha(c0),cleared=runs[i][arm]['reset']))
            for j,e in enumerate(es[:4],1):
                requested=j in runs[i][arm]['reset']
                expect=blank() if requested else original['priv'][j-1]
                require(priv[j-1]==expect,'private exposure')
                query=readable(runs[i][arm],e)['request']
                require(query==fixed_request(q,4,j,expect,c0,[],cfg)[0],'rebuild failure')
                if requested:
                    require(all(a in query['messages'][1]['content'] for a in ['Verified facts of your own (local proofs)\nempty\n','Private note\nempty\n','Last own attempt\nempty\n','Private Lean feedback\nempty\n']),'private content after reset')
        comp={'placebo':(d['on0'],d['placebo']),
              'off_splice':([(d['off4'] if j%4+1 in reset else d['off0'])[j] for j in range(12)],d['off2'])}
        for k in (0,2,4):comp['same_exposure_'+str(k)]=(d['on'+str(k)],d['off'+str(k)])
        for g in ('on','off'):
            comp[g+'_reset_two']=(d[g+'0'],d[g+'2'])
            comp[g+'_reset_all']=(d[g+'0'],d[g+'4'])
        for label,(a,b) in comp.items():
            v=compare_matched(a,b)
            require(all(v[k]==x for k,x in checks[i]['comparisons'][label].items()),'control mismatch')
            res.append(dict(id=i,kind=label,mask=''.join(map(str,reset)),**v))
            for j,(x,y) in enumerate(zip(a[:4],b[:4]),1):
                condition=('k4' if label.endswith('_reset_all') else
                    ('k2_reset' if j in reset else 'k2_keep') if label.endswith('_reset_two') else label)
                sameprompt=x['req_sha']==y['req_sha']
                require(sameprompt==(condition not in ['k4','k2_reset']),'unexpected intervention input')
                initial.append(dict(id=i,seat=j,comparison=label,condition=condition,n=1,same_prompt=int(sameprompt),
                           both=int(x['has_action'] and y['has_action']),empty_both=int(not(x['has_action'] or y['has_action'])),
                           exact=int(x['reply_sha']==y['reply_sha']),same=int(x['action']==y['action']),
                           same_active=int(x['has_action'] and y['has_action'] and x['action']==y['action']),
                           same_verdict=int(x['verified']==y['verified'])))
    if not partial:require(len(res)==len(picks)*9 and len(origins)==7*len(picks),'size')
    def condense(r,key):
        d=defaultdict(Counter)
        for v in r:
            d[v[key]].update({k:value for k,value in v.items() if type(value) in (bool,int) and k!='seat'})
            if key=='kind':d[v[key]]['team_mismatch']+=int(v['ya']!=v['yb'])
        return {k:dict(v) for k,v in d.items()}
    if res:
        write_table('paired_diagnostics.csv',res);write_table('initial_actions.csv',initial)
        put(ROOT/'analysis/controls.json',dict(n=len(origins),origin_checks=origins,initial=condense(initial,'condition'),matched=condense(res,'kind')))
        for a,b in condense(initial,'condition').items():
            print(a,'same input',b['same_prompt'],'same action',b['same'],'n',b['n'],'active match',b['same_active'],b['both'])
    return res
if __name__=='__main__':
    import sys
    controls('--interim' in sys.argv)
