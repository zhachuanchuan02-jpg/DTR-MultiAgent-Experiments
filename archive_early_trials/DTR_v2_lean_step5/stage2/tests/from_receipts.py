"""Scoring B, using the clean Lean index for every success and dependency.
Only unsuccessful Lean messages and visibility in the raw transcript supplement receipts.
No online scorer, solver, or experiment design libraries are used here.
"""
from rawcodec import B,read_json,decode,event,raw,digest
from collections import Counter,defaultdict
import re,json,sys
GROUPS={
  'apply':'refine exact exact_mod_cast apply',
  'search':'aesop tauto grind',
  'structure':'obtain by_cases induction rcases cases ext constructor',
  'algebra':'ring_nf ring linear_combination polyrith field_simp',
  'rewriting':'change simpa simp simp_all rw rwa subst unfold',
  'arithmetic':'positivity interval_cases norm_num decide linarith nlinarith omega'}
types={k:g for g,s in GROUPS.items()for k in s.split()}
vocabulary=set(types)|set('intro gcongr left right have contradiction by_contra specialize convert norm_cast push_cast congr rfl use calc funext'.split())
def tactics(text):
    clean='\n'.join(x.partition('--')[0] for x in text.split('\n'))
    return [k for k in re.findall(r'(?<![.\w])(\w+)\b',clean)if k in vocabulary]
def route(x):
    result=next((types[k]for k in x if k in types),None)
    return result or ('other' if x else '')
def errkey(msg,code):
    if not msg or not code or 'forbidden'in msg or 'empty or oversize'in msg:return None
    loc=re.search('<input>:(\\d+):\\d+:',msg)
    which=int(loc[1])-3 if loc else 0
    lines=code.splitlines();line=lines[which if 0<=which<len(lines)else 0]
    tactic=(tactics(line)or tactics(code)or ['other'])[0]
    head=re.split(r'error(?:\([^)]*\))?:\s*',msg,maxsplit=1)[-1].split('\n')[0]
    head=re.sub(r'<input>:[\d:]+|\b(?:[a-z]|h\w*)\b|[✝†]\w*','_',head).strip()[:110]
    constants=re.findall(r'\b(?:[A-Z]\w*\.\w+|\d+)\b',line)
    return head+'|'+tactic+'|'+','.join(constants[:4])
def gather(q,a,graph,events):
    start=1 if a=='prefix' else 4
    assignment=read_json(B/'data/assign'/(q+'.json'));table=[]
    mask=sorted(assignment['mask_order'][:int(a[-1])])if start==4 else []
    linkcounts=Counter();use={}
    for r in range(start,start+3):
        for i in (1,2,3,4):
            idx=event(q,a,r,i,'full');lem=event(q,a,r,i,'lemma')
            msg=raw(q,a,r,i);s=decode(msg['content'])
            e=events[(r-start)*4+i-1];err=errkey(e['full'].get('error'),s['proof'])
            seq=tactics(s['proof'])
            goal=idx in graph;fact=lem in graph
            if goal:assert not err
            x=re.sub(r'--[^\n]*','',s['justify']);named=set(re.findall(r'(?<![.\w])L[1-6][1-4](?!\w)',x))
            shared=bool(fact and r in [2,4,5]and (named|set(graph[lem])).issubset(e['public_in']))
            for k in [idx,lem]:
                if k not in graph:continue
                use[k]=graph[k]
                for t in graph[k]:
                    if int(t[1])>=r:continue
                    if int(t[2])==i:linkcounts['own']+=1
                    else:
                        linkcounts['peer']+=1
                        linkcounts['peer_new' if t[1]>'3'else 'peer_old']+=1
                        if k==idx:linkcounts['peer_full']+=1
            table.append(dict(i=i,r=r,role=assignment['roles'][i-1],y=int(goal),fact=int(fact),shared=int(shared),
                private=int(fact and not shared),err=err,route=route(seq),tokens=seq,attempt=int(bool(s['proof'])),
                cut=int(msg['finish']=='length'),dup=int(s['markers'].count('PROOF')>=2),
                unsafe=int(e['full'].get('error','').startswith('safety:')),chars=len(msg['content']),
                signature=tuple(' '.join(s[k].split())for k in ('fact','justify','proof'))))
    return table,linkcounts,mask,use
def compress(q,a,tab,pref,mask,links):
    def total(k,t):return sum(v[k]for v in t)
    def err(t):return [v['err']for v in t if v['err']]
    old=set(k for k in err(pref)if err(pref).count(k)>1)
    seats=[]
    for s in range(1,5):
        h=tab[s-1::4];tail=h[-1];errlist=err(h)
        other=set(err([v for v in tab if v['i']!=s]))
        last=pref[8+s-1]['route'];f=h[0]['route'];lastcode=tail['signature']
        seats.append(dict(q=q,arm=a,seat=s,role=tail['role'],reset=int(s in mask),y=max(v['y']for v in h),
            wins=total('y',h),errors=len(errlist),recurrence=sum(c-1 for c in Counter(errlist).values()),
            old_hits=len([k for k in errlist if k in old]),peer_errors=len([k for k in errlist if k in other]),
            truncated=total('cut',h),attempts=total('attempt',h),facts=total('fact',h),private=total('private',h),r3fact=tail['fact'],
            last_chars=tail['chars'],reply_chars=total('chars',h),stale=int(tail['err']is not None and tail['err']==h[1]['err']),
            same_action=int(any(lastcode)and h[1]['signature']==lastcode),route_cont=int(f!=''and last==f),
            route_comparable=int(last!=''and f!=''),out_routes=len(set(v['route']for v in h if v['route'])),last_route=tail['route'],first_route=f))
    same=both=div=collapse=prev=0
    for i in range(3):
        rr=tab[4*i:4*(1+i)];d=Counter(err(rr));n=sum(d.values())
        both+=n*(n-1)//2;same+=sum(c*(c-1)//2 for c in d.values())
        prev+=len([k for k in err(rr)if k in err(tab[:4*i])])
        routes=Counter(c['route']for c in rr if c['route'])
        div+=len(routes);collapse+=int(len(routes)==1 and sum(routes.values())>=3)
    em=err(tab);success=[v['r']for v in tab if v['y']]
    row=dict(q=q,arm=a,solved=int(bool(success)),mask=mask,z=[s['y']for s in seats],wins=len(success),first=success[0]if success else 0,
        facts=total('fact',tab),shared=total('shared',tab),private=total('private',tab),attempts=total('attempt',tab),
        complete=total('attempt',[v for v in tab if not v['cut']]),cut=total('cut',tab),duplicates=total('dup',tab),safety=total('unsafe',tab),
        errors=len(em),repeated=len([e for j,e in enumerate(em)if e in em[:j]]),cross_round=prev,e0=len(old),e0hit=len(old.intersection(em)),
        err_hits=len([k for k in em if k in old]),pairs=18,paired_errors=both,same=same,diversity_sum=div,collapse=collapse,
        tactics=len(set(sum([c['tokens']for c in tab],[]))),**{k:links[k]for k in ('own','peer','peer_old','peer_new','peer_full')})
    return row,seats
def score(verified,seq):
    graph={x['event']:x['semantic']for x in verified if x['match']}
    assert len(graph)==len(verified)
    made={};output=[];prefix={};allseats=[]
    for q,a in seq:
        r=read_json(B/'logs/runs'/q/(a+'.json'))
        t,c,m,g=gather(q,a,graph,r['events'])
        if a=='prefix':prefix[q]=t
        one,s=compress(q,a,t,prefix[q],m,c)
        output.append(one);allseats+=s;made.update(g)
    assert graph==made
    return {'runs':output,'seats':allseats,'links':graph}
def main():
    verified=read_json(B/'analysis/Stage2Audit.json')
    seq=[(k['id'],'prefix')for k in read_json(B/'data/attempts.json')]+read_json(B/'data/split.json')['order']
    out=score(verified['items'],seq)
    (B/'analysis/receipt_score.json').write_text(json.dumps(out,sort_keys=True,ensure_ascii=False,separators=(',',':'))+'\n')
    print('Scoring B',len(out['runs']),'runs from',len(out['links']),'clean receipts')
if __name__=='__main__':main()
