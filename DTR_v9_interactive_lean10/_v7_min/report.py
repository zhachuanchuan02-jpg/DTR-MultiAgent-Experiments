"""Fully paired, complete follow-up only. No transport or Lean calls."""
from core import *
from common import check_sha, DOM
from selection import select
from concurrent.futures import Future
from math import comb
from collections import Counter

def exact(b,c):
    n=b+c
    return min(1.,2*sum(comb(n,j) for j in range(min(b,c)+1))/(1<<n))

def metrics(events):
    wins=[e for e in events if e['verified']]
    old=any(e['seat']==1 for e in wins)
    new=any(e['seat']!=1 for e in wins)
    first=min((e['round'] for e in wins),default=6)
    m=Counter(win=int(bool(wins)),old=int(old),new=int(new),only=int(new and not old),
              late=int(new and not old and first>=4))
    for e in events:
        m['tokens']+=e['tokens']
        m['calls']+=1
        if e['round']>first:
            m['saved_calls']+=1
            m['saved_tokens']+=e['tokens']
        for field in ('lemma','full'):
            proof=e[field]
            if not proof or not proof['ok']:continue
            for ref in set(proof['semantic']):
                src=int(ref[-1])
                dst=e['seat']
                direction='self' if src==dst else '1>N' if src==1 else 'N>1' if dst==1 else 'N>N'
                m[field+' '+direction]+=1
    return m

def report(out):
    plan=read(out/'plan.json')
    cohort=read(out/'cohort.json')
    n=len(cohort)
    arms=plan['arms']
    require(len(set(cohort))==n and read(out/'end.json')['enrolled']==n,'incomplete cohort')
    totals={a:Counter() for a in arms}
    wins={a:set() for a in arms}
    prefix_calls=prefix_tokens=0
    def replay(q):
        nonlocal prefix_calls,prefix_tokens
        key=q['id']
        d=out/key/'prefix'
        chain=[]
        for r in (1,2):
            row=check_sha(read(d/f'r{r}.json'),'prefix')
            require(row['parent']==sha(chain[-1] if chain else None),'prefix drift')
            chain.append(row['items'])
            for i in range(1,5):
                prefix_tokens+=read(d/f'r{r}s{i}.reply')['usage']['total_tokens']
                prefix_calls+=1
        snap=read(d/'snapshot.json')
        require(snap==dict(history=sha(chain),solved=any(e['verified'] for e,_,_ in sum(chain,[]))),'snapshot drift')
        future=Future()
        future.set_result(snap)
        return future
    pairs=select(plan['pool'],plan['n'],replay)
    selected=[q['id'] for q,_ in pairs]
    domains=Counter(q['domain'] for q,_ in pairs)
    facts=set()
    require(selected==cohort,'selection drift')
    for key in cohort:
        for a in arms:
            d=out/key/a
            parent=read(d.parent/'prefix/snapshot.json')
            events=[]
            for r in (3,4,5):
                obj=check_sha(read(d/f'r{r}.json'),a)
                require(obj['parent']==sha(parent),'arm drift')
                parent=obj['items']
                require([e['seat'] for e,_,_ in parent]==[1,2,3,4],'seat drift')
                for e,_,_ in parent:
                    reply=read(d/("r%ds%d.reply"%(r,e['seat'])))
                    require(e['round']==r and e['req_sha']==reply['request_sha'] and e['reply_sha']==sha(reply['content']),'receipt drift')
                    events.append(dict(e,tokens=reply['usage']['total_tokens']))
            if a==arms[2] and any(e['seat']==1 and e['round'] in (3,4)
                                  and e['lemma'] and e['lemma']['ok'] for e in events):
                facts.add(key)
            m=metrics(events)
            totals[a].update(m)
            if m['win']:wins[a].add(key)
    lines=[f"# DTR v7 · 目标 {plan['n']} · 筛查 {prefix_calls//8} · 实入 {n}",
           f"共享前缀 {prefix_calls} 席，{prefix_tokens} tokens。T0 的席1同样空白。晚胜要求新人首次成功在 r4–5 且席1从未成功。",
           'r4–5：fact_off 仅阻断席1→席2–4 的新卡；席1照常收卡，席2–4 照常互收。fact_only 仅恢复席1的已验 FACT。',
           '', '|臂|胜题|成功率|席1|新人并集|仅新人|仅新人晚胜|后缀调用|tokens|可省调用|可省 tokens|',
           '|---|'+'---:|'*10]
    hist=Counter(sum(key in wins[a] for a in arms) for key in cohort)
    health=dict(floor=hist[0],unanimous=hist[4],split=n-hist[0]-hist[4],
                domains={d:domains[d] for d in DOM},fact_questions=len(facts),n=n)
    def ratio(k):return f'{k}/{n} ({k/n:.2%})' if n else '0/0 (NA)'
    diagnostics=['','## 健康度诊断','',
        f"- 四臂全败（地板率） {ratio(hist[0])}",
        f"- 四臂全胜 {ratio(hist[4])}",
        f"- 有效分歧（1–3 臂胜） {ratio(health['split'])}",
        '- 四领域入组 '+ ' / '.join(f'{d} {domains[d]}' for d in DOM),
        f'- {arms[2]} 老手席 1 在 r3–r4 至少产出一条已验 FACT {ratio(len(facts))}']
    lines[3:3]=diagnostics
    print('\n'.join(diagnostics))
    if not n:
        write(out/'report.md','\n'.join(lines[:3+len(diagnostics)])+'\n\n候选池耗尽，无未解题入组，不计算胜率或检验。\n')
        put(out/'metrics.json',dict(health=health,totals=totals,wins={a:[] for a in arms}))
        print(lines[0])
        return
    for a,m in totals.items():
        lines.append('|'+a+'|'+ '|'.join(map(str,[m['win'],format(m['win']/n,'.2%'),m['old'],m['new'],m['only'],m['late'],m['calls'],m['tokens'],
                    format(m['saved_calls']/m['calls'],'.2%'),format(m['saved_tokens']/m['tokens'],'.2%') if m['tokens'] else 'NA']))+'|')
    allm=sum(totals.values(),Counter())
    t=prefix_tokens+allm['tokens']
    lines+=['', '首胜整轮后停止的反事实节约，按已交付席位，含全部筛查合计调用 %.2f%%，tokens %s。'%(100*allm['saved_calls']/(prefix_calls+allm['calls']),format(allm['saved_tokens']/t,'.2%') if t else 'NA'),
            '', '## 双侧精确 McNemar · 题级胜负，原始 p，三比较未校正','']
    f=arms[2]
    for a,label in zip([arms[1],arms[3],arms[0]],['TIP 去除','纯已验 FACT 正向传递','相对空白总变化']):
        b,c=len(wins[f]-wins[a]),len(wins[a]-wins[f])
        lines.append(f'- {label}，{f} vs {a}，独胜 {b}/{c}，差 {(b-c)/n:+.2%}，p={exact(b,c):.10g}')
    lines+=['','## 内核直接依赖边','每个成功证明项按不同 FACT ID 计数。依次为自身、席1→新人、新人→席1、新人→新人。含本席前缀依赖，排除纯文本提及。','']
    for a,m in totals.items():
        for field in ('full','lemma'):
            lines.append(f'- {a} {field} '+str([m[field+' '+x] for x in ('self','1>N','N>1','N>N')]))
    write(out/'report.md','\n'.join(lines)+'\n')
    put(out/'metrics.json',dict(health=health,totals=totals,wins={a:sorted(v) for a,v in wins.items()}))
    print(lines[0])
if __name__=='__main__':report(ROOT/'run')
