from check import audit
from pilot import *
import math
n=int(sys.argv[1])
require(n in (50,150),'archived report is read-only')
out=output(n)
ARMS=arms(out)
ids=audit(out)
require(len(ids)==n,'size')
dest=out/'t6_extension' if n==50 else out
lines=[]
add=lines.append
add(f'# 全清与单席移植 DeepSeek disabled · {n} 题\n')
plan=read(out/'plan.json')['pool']
counts=collections.Counter(x['domain'] for x in plan if x['id'] in ids)
prefix=len(list(out.glob('*/prefix/snapshot.json')))
add(f'按原池顺序分领域入组。v5 的 72 题经题名、ID、声明及类型哈希比对排除 64 道重合，另 8 道不在池内。共筛 {prefix} 题，前缀解出 {prefix-n} 题。入组 {dict(counts)}。每题同一冻结历史，后缀 {len(ARMS)} 臂各 12 席。已逐臂核对快照、轮次、空白新人输入、可见席位和获胜证明公理。\n')
add('## 笔记覆盖\n\n|类别|有记录题数|平均条/题|平均字符/题|平均字符/条|\n|---|---:|---:|---:|---:|')
noteslist=[read(out/q/'prefix/snapshot.json')['notes'] for q in ids]
for k in ('lemma','idea','fail'):
    z=[s[k] for s in noteslist]
    texts=[f"{i} : {f['goal']}" for d in z for i,f in d.items()] if k=='lemma' else sum(z,[])
    size=sum(map(len,texts))
    add(f'|{k}|{sum(map(bool,z))}/{n}|{len(texts)/n:.2f}|{size/n:.1f}|{size/max(1,len(texts)):.1f}|')
add('\n按全部入组题计，空记录为零。汇集前缀四席两轮，按文本去重。引理只展示核验后的编号与命题，使用时重验依赖。思路来自过滤后的公开 TIP，失败记录来自失败主证明的策略名和报错首行摘要。字符不计栏目标题。\n')
raw=[]
for q in ids:
    ev=[e for r in (1,2) for e,_,_ in read(out/q/'prefix'/f'r{r}.json')['items']]
    raw.append(dict(id=q,verified=sum(bool(e['lemma'] and e['lemma']['ok']) for e in ev),quarantine=sum(e['quarantined'] for e in ev),attempts=sum(e['attempted'] for e in ev)))
put(dest/'raw.json',raw)
add(f"\n过滤及去重前，有 {sum(x['verified']>0 for x in raw)} 题获得过核验通过的中间命题，共 {sum(x['verified'] for x in raw)} 条。通过核验不保证命题有用。前缀受 v5 过滤影响的回复共 {sum(x['quarantine'] for x in raw)} 席。")
add('\n|领域|池内可用|实筛|未解入组|按观察比例估计正式所需筛题|\n|---|---:|---:|---:|---:|')
estimate=0
for j,d in enumerate(DOM):
    candidates=[x for x in plan if x['domain']==d]
    screened=sum((out/x['id']/'prefix/snapshot.json').exists() for x in candidates)
    need=screened*(n//4+int(j<n%4))/counts[d]
    estimate+=need
    add(f'|{d}|{len(candidates)}|{screened}|{counts[d]}|{need:.1f}|')
add(f'\n按 {[n//4+int(j<n%4) for j in range(4)]} 分配约需筛 {estimate:.1f} 题。样本为按序停止抽取，后部题目难度可能变化。')

add('## 胜题与新人首胜\n\n|组|胜题|成功率|席1|席2–4并集|两边均胜|仅新人|仅新人且首胜 r4–5|其中证明依赖席1新引理|\n|---|---:|---:|---:|---:|---:|---:|---:|---:|')
stats={}
detail=[]
for a in ARMS:
    sets=[set() for _ in range(7)]
    for q in ids:
        ev=[e for r in (3,4,5) for e,_,_ in read(out/q/a/f'r{r}.json')['items'] if e['verified']]
        one=any(e['seat']==1 for e in ev)
        others=[e for e in ev if e['seat']!=1]
        late=not one and bool(others) and others[0]['round']>=4
        dep=late and any(set(e['full']['semantic'])&{'L31','L41'} for e in others)
        for s,ok in zip(sets,[ev,one,others,one and others,others and not one,late,dep]):
            if ok:s.add(q)
        detail.append(dict(id=q,arm=a,winners=[[e['round'],e['seat'],e['full']['semantic']] for e in ev]))
    stats[a]=sets
    add(f'|{a}|{len(sets[0])}/{n}|{len(sets[0])/n:.1%}|'+'|'.join(str(len(s)) for s in sets[1:])+'|')
put(dest/'wins.json',detail)
add('\n席 1 与新人均按三轮内至少一次通过计。仅新人要求席 1 三轮全未解。r3 新人均不读同伴卡，r4–5 首胜是时间上符合扩散的候选。T4 全程独立，且笔记组合不同，无法单独识别交流的因果作用。证明依赖列只计内核识别的席 1 后缀引理引用。\n')
if KEEP in ARMS:add('T5 为留任正对照。席 1 延续前两轮私有状态并读取 r2 同伴卡，席 2–4 空白起步。r4–5 全员交流。')
if FACT_ONLY in ARMS:
    add('T6 与 T5 的 r3 输入相同。r4–5 只删席 1 给新人的 TIP，保留公开核验 FACT。')
    add('\n## 按题配对（双侧精确 McNemar，探索性，未校正）\n\n|比较|指标|净增|新增|减少|p|\n|---|---|---:|---:|---:|---:|')
    for control in (ARMS[0],KEEP):
        for k,label in [(0,'总胜题'),(1,'席1'),(2,'席2–4并集'),(4,'仅新人'),(5,'仅新人晚胜')]:
            x,y=stats[FACT_ONLY][k],stats[control][k]
            g,l=len(x-y),len(y-x)
            pval=min(1,2*sum(math.comb(g+l,j) for j in range(min(g,l)+1))/2**(g+l))
            add(f'|T6 vs {control[:2]}|{label}|{g-l}|{g}|{l}|{pval:.6g}|')
    add('')
add('### 各席首胜轮次\n\n依次为席 1 至 4，短横线表示未胜。\n\n|题号|'+''.join(a[:2]+'|' for a in ARMS)+'\n|'+'---|'*(1+len(ARMS)))
for q in ids:
    values=[]
    for a in ARMS:
        wins=next(x['winners'] for x in detail if x['id']==q and x['arm']==a)
        values.append('`'+''.join(str(next((r for r,i,_ in wins if i==j),'-')) for j in SEATS)+'`')
    add('|'+q+'|'+'|'.join(values)+'|')
add('')
base=stats[ARMS[0]]
scores=[]
for a in ARMS[1:]:
    sets=stats[a]
    gain,loss=sets[5]-base[5],base[5]-sets[5]
    add(f"- {a} 相对 T0 的仅新人晚胜新增 {len(gain)} 题（{', '.join(sorted(gain)) or '无'}），减少 {len(loss)} 题（{', '.join(sorted(loss)) or '无'}）。总胜题配对新增/减少 {len(sets[0]-base[0])}/{len(base[0]-sets[0])}。")
    if a in ARMS[1:4]:scores.append((len(gain)-len(loss),a))
best=max(v for v,a in scores)
add('\n以仅新人晚胜相对 T0 的净增为探索指标，'+('建议优先复测 '+'、'.join(a for v,a in scores if v==best)+f'（净增 {best} 题）。' if best>0 else '没有一类笔记显示正向净增，暂不据此筛掉任何类别。')+'小样本排名不构成因果证据。正式识别需为相同笔记另设关交流对照。\n')
r=[(f,read(f)) for f in out.glob('*/*/*.reply')]
require(len(r)==prefix*8+n*12*len(ARMS),'receipt count')
suffix=[x for f,x in r if f.parent.name!='prefix']
allx=[x for f,x in r]
def tokens(xs,k='total_tokens'):return sum(x['usage'][k] for x in xs)
t=read(out/'end.json')['end']
elapsed=t-read(out/'clock.json')['start']
dt=t-read(out/'suffix.json')['start']
errors=collections.Counter(str(read(f)['status']) for f in out.glob('*/*/*.try*'))
add('## 消耗与计时')
add(f"{len(r)} 席，输入 {tokens(allx,'prompt_tokens'):,}，输出 {tokens(allx,'completion_tokens'):,}，总计 {tokens(allx):,} tokens。重试 {sum(x['attempt']-1 for x in allx)} 次。")
add(f"每题每臂后缀平均 {tokens(suffix)/(len(ARMS)*n):,.1f} tokens。含复用记录。此次目录启动至结束 {elapsed:.1f} 秒，后缀阶段 {dt:.1f} 秒，含中断间隔。")
if n==50:
    elapsed6=read(dest/'end.json')['end']-read(dest/'clock.json')['start']
    new=[x for f,x in r if f.parent.name==FACT_ONLY]
    require(len(new)==600,'T6 count')
    add(f'上述计时仅指历史六组实验。T6 增补 {len(new)} 席，{tokens(new):,} tokens，耗时 {elapsed6:.1f} 秒，含中断。')
add('入组顺序 '+', '.join(ids))
s='\n'.join(lines)+'\n'
write(dest/'report.md',s)
if n==50:Path('/tmp/dtr_v6_transplant_ds_main50_report.md').write_text(s)
print(s,flush=True)
