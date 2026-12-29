"""Reproduce v2 strategy categories and concrete dependence diagnostics; group by independent problem."""
from base import *
from accounting import table
from collections import Counter,defaultdict
from itertools import combinations
import sqlite3,math
from replay import ARMS,parse,S
DOM=['alg','num','dis','fun']
CATEGORIES={
 'algebra':'ring ring_nf linear_combination field_simp polyrith',
 'arithmetic':'nlinarith linarith omega norm_num interval_cases decide positivity',
 'structure':'rcases cases induction by_cases constructor obtain ext',
 'rewriting':'simp simp_all simpa rw rwa unfold change subst',
 'apply':'exact apply refine exact_mod_cast',
 'search':'grind aesop tauto'}
TAG={s:k for k,v in CATEGORIES.items() for s in v.split()}
def tactic_category(ts):
    return next((TAG[t] for t in ts if t in TAG),'other' if ts else '')
def interval(n,k):
    if not n:return []
    z=1.95996398454;p=k/n
    mean=(p+z*z/(2*n))/(1+z*z/n);r=z*math.sqrt(p*(1-p)/n+z*z/(4*n*n))/(1+z*z/n)
    return [round(max(0,mean-r),5),round(min(1,mean+r),5)]
def block(p,a):return read(DATA/'blocks'/p/(a+'.json'))
def count_lead(s):return bool(re.match(r'^\s*:=\s*by(?:\s|$)',s))
def proof_refs(result):
    g={p['name']:p['deps'] for p in result['proofs']}
    head=result['proofs'][-1]['name']
    stack=g[head].copy();seen=set()
    while stack:
        key=stack.pop()
        if key in seen:continue
        seen.add(key);stack.extend(g[key])
    return sorted('L'+k[8:] for k in seen)
def run():
    plan=read(DATA/'precommit.json')['body'];qs=plan['questions']
    sel=read(DATA/'selection.json');ids=sel['selected']
    prefix={p:block(p,'prefix') for p in qs}
    C=sqlite3.connect((LOG/'probe.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    outputs={(p,a,r,i):json.loads(v) for p,a,r,i,v in C.execute("select p,arm,r,i,answer from seats where status='ok'")}
    C.close()
    evidence=read(AUDIT/'independent_certification.json')
    decisions={};prefixes=[];arms=[];all_cases=[];routes=[];collabs=[];patterns=[]
    for p,b in prefix.items():
        e=b['events']
        passed=[x['round'] for x in e if x['verified']]
        row=dict(p=p,domain=qs[p]['domain'],source_id=qs[p]['source_id'],solved=int(bool(passed)),first_success=min(passed,default=''),
          full=len(passed),lemmas=sum(bool((x['lemma'] or {}).get('ok')) for x in e),public=sum(x['shared'] for x in e),
          eligible=int(not b['solved']),selected=int(p in ids),length=sum(x['finish']=='length' for x in e),
          extra_wrapper=sum(count_lead(parse(outputs[p,'prefix',x['round'],x['seat']]['content'])['proof']) for x in e))
        prefixes.append(row)
    bydomain={}
    for d in DOM:
        family=[x for x in prefixes if x['domain']==d]
        bydomain[d]={k:sum(x[k] for x in family) for k in ('solved','eligible','selected')}
        bydomain[d]['round1']=sum(x['first_success']==1 for x in family)
        bydomain[d]['round2_new']=sum(x['first_success']==2 for x in family)
    for p in ids:
        old=prefix[p]['events']
        repeated={s for s,n in Counter(e['error'] for e in old if e['error']).items() if n>=2}
        decisions[p]=dict(p=p,domain=qs[p]['domain'])
        for a in ARMS:
            b=block(p,a);es=b['events'];decisions[p][a]=int(b['solved']);reset=b['reset']
            self_same=pair_same=history_hits=0;history=set()
            for t in range(0,12,4):
                es4=es[t:t+4]
                pair_same+=sum(bool(x['error']) and x['error']==y['error'] for x,y in combinations(es4,2))
                history_hits+=sum(x['error'] in history for x in es4 if x['error'])
                history.update(x['error'] for x in es4 if x['error'])
            for i in S:
                cols=[e for e in es if e['seat']==i];before=old[4+i-1]
                require(before['round']==2 and before['seat']==i and cols[0]['round']==3,'strategy pairing')
                start=tactic_category(before['tactics']);after=tactic_category(cols[0]['tactics'])
                rs=dict(p=p,domain=qs[p]['domain'],arm=a,seat=i,role=cols[0]['role'],reset=int(i in reset),
                        prefix2=start,suffix1=after,comparable=int(bool(start and after)),same=int(bool(start) and start==after),
                        solved=int(any(e['verified'] for e in cols)),mode=a[:-1],k=int(a[-1]))
                routes.append(rs)
                self_same+=sum(bool(e['error']) and e['error']==f['error'] for e,f in zip(cols,cols[1:]))
            for e in es:
                i=e['seat'];r=e['round'];ans=outputs[p,a,r,i];parts=parse(ans['content'])
                u=ans['usage']
                refs=[int(k) for k in re.findall(r'(?i)\bfrom seat\s*([1-4])\b',parts['tip']) if int(k)!=i]
                st=dict(p=p,arm=a,r=r,i=i,reset=int(i in reset),solved=int(e['verified']),length=int(e['finish']=='length'),empty=int(not ans['content']),
                    missing=int(not e['attempted']),extra_wrapper=int(count_lead(parts['proof'])),cap=int(u['completion_tokens']==4096),
                    lemma=int(bool((e['lemma'] or {}).get('ok'))),public=int(e['shared']),v2_old=int(e['error'] in repeated),err=int(bool(e['error'])),
                    from_seat=int(bool(refs)),multiple_proof=int(e['markers'].count('PROOF')>1),tokens=u['total_tokens'],safety=int('safety:' in e['full'].get('error','')),
                    withheld=int(e['tip_policy']!='ok'),no_tip=int(not parts['tip']),semantic_peer=0,new_peer=0)
                for key in ('full','lemma'):
                    w=e[key]
                    if not w or not w['ok']:continue
                    direct=[k for k in w['semantic'] if int(k[2])!=i]
                    trans=[k for k in proof_refs(w) if int(k[2])!=i]
                    require(all(k in e['visible_in'] and int(k[1])<r for k in direct),'nonvisible citation')
                    require(a.startswith('on') or not any(int(k[1])>2 for k in trans),'off transit leak')
                    st['semantic_peer']|=int(bool(direct))
                    st['new_peer']|=int(any(int(k[1])>2 for k in direct))
                    if trans:
                        collabs.append(dict(p=p,arm=a,r=r,seat=i,kind=key,via=','.join(trans),direct=','.join(direct),
                                     frozen=sum(int(k[1])<=2 for k in direct),new=sum(int(k[1])>2 for k in direct),
                                     own_refs=sum(int(k[2])==i for k in w['semantic'])))
                all_cases.append(st)
                if e['error']:patterns.append(dict(p=p,arm=a,r=r,i=i,v2=e['error'],recurrent=int(e['error'] in repeated)))
            arms.append(dict(p=p,arm=a,domain=qs[p]['domain'],solved=int(b['solved']),reset=''.join(map(str,reset)),
                first_r=min((e['round']-2 for e in es if e['verified']),default=''),verified=sum(e['verified'] for e in es),
                length=sum(e['finish']=='length' for e in es),old_signatures=len(repeated),
                old_hits=sum(e['error'] in repeated for e in es),simultaneous_error=pair_same,earlier_round_error=history_hits,
                same_seat_error=self_same,role_pair=''.join(map(str,sorted(qs[p]['assignment']['roles'][i-1] for i in reset)))))
        decisions[p]['wins']=sum(decisions[p][a] for a in ARMS)
    def routegrp(g):
        return dict(all=len(g),same=sum(x['same'] for x in g),comparable=sum(x['comparable'] for x in g),solved=sum(x['solved'] for x in g))
    summary={}
    for label,sub in [('all',routes),('half',[v for v in routes if v['k']==2]),('on',[v for v in routes if v['mode']=='on']),('off',[v for v in routes if v['mode']=='off'])]:
        summary[label]={name:routegrp([v for v in sub if v['reset']==r]) for r,name in enumerate(['kept','reset'])}
    values=list(decisions.values());n=len(ids);dead=sum(x['wins']==0 for x in values);full=sum(x['wins']==6 for x in values)
    require(len(all_cases)==72*n and sum(x['full']+x['lemmas'] for x in prefixes)+sum(x['solved']+x['lemma'] for x in all_cases)==evidence['accepted'],'certificate cardinality')
    arm_wins={a:sum(x[a] for x in values) for a in ARMS}
    p_stats=dict(solved=sum(x['solved'] for x in prefixes),unsolved=len(sel['unsolved']),n=16,eligible_CI=interval(16,len(sel['unsolved'])),
        round1=sum(x['first_success']==1 for x in prefixes),round2_new=sum(x['first_success']==2 for x in prefixes),
        bydomain=bydomain,length=sum(x['length'] for x in prefixes),extra_wrapper=sum(x['extra_wrapper'] for x in prefixes))
    outcomes=dict(n=n,dead=dead,all_win=full,split=n-dead-full,recovered=n-dead,by_arm=arm_wins,
        dead_CI=interval(n,dead),arm_successes=sum(arm_wins.values()),pool=values,
        dead_ids=[x['p'] for x in values if not x['wins']],allwin_ids=[x['p'] for x in values if x['wins']==6])
    diagnostics={k:sum(x[k] for x in all_cases) for k in ['length','cap','missing','extra_wrapper','empty','lemma','public','v2_old','err','from_seat','semantic_peer','new_peer','multiple_proof','solved','safety','withheld','no_tip']}
    diagnostics.update(total=len(all_cases),routes=summary,peer_proofs=sum(bool(x['direct']) for x in collabs),
        via_proofs=len(collabs),frozen_edges=sum(x['frozen'] for x in collabs),new_edges=sum(x['new'] for x in collabs),
        new_full_edges=sum(x['new'] for x in collabs if x['kind']=='full'),
        peer_goals=sum(x['kind']=='full' and bool(x['direct']) for x in collabs),
        paired_hits=sum(x['simultaneous_error'] for x in arms),pairs=18*len(arms),
        recurrence=sum(x['same_seat_error'] for x in arms),transitions=8*len(arms),
        old_blocks=sum(x['old_hits']>0 for x in arms),blocks=len(arms),across=sum(x['earlier_round_error'] for x in arms),
        old_ids=sorted(set(x['p'] for x in arms if x['old_signatures'])),old_hits_ids=sorted(set(x['p'] for x in arms if x['old_hits'])))
    for name,ls in [('by_prefix',prefixes),('arm_matrix',values),('by_arm',arms),('strategy',routes),('suffix_seats',all_cases),('adoption',collabs),('errors',patterns)]:
        table(AUDIT/(name+'.csv'),ls)
    out=dict(prefix=p_stats,suffix=outcomes,diagnostics=diagnostics)
    put(AUDIT/'outcomes.json',out)
    print(p_stats);print(outcomes);print(diagnostics)
if __name__=='__main__':run()
