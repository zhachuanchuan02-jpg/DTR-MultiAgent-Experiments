from check import audit
from pilot import *
import statistics
n=int(sys.argv[1])
out=ROOT/('pilot' if n==20 else 'formal')
ids=audit(out)
assert len(ids)==n
lines=[]
add=lines.append
add(f'# 全清与单席移植 D+A · {n} 题\n')
plan=read(out/'plan.json')['pool']
counts=collections.Counter(x['domain'] for x in plan if x['id'] in ids)
prefix=len(list(out.glob('*/prefix/snapshot.json')))
add(f'按原池顺序分领域入组。v5 的 72 题经题名、ID、声明及类型哈希比对排除 64 道重合，另 8 道不在池内。共筛 {prefix} 题，前缀解出 {prefix-n} 题。入组 {dict(counts)}。每题同一冻结历史，后缀 5 臂各 12 席。已逐臂核对快照、轮次、空白新人输入、可见席位和获胜证明公理。\n')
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
put(out/'raw.json',raw)
add(f"\n过滤及去重前，有 {sum(x['verified']>0 for x in raw)} 题获得过核验通过的中间命题，共 {sum(x['verified'] for x in raw)} 条。通过核验不保证命题有用。前缀受 v5 过滤影响的回复共 {sum(x['quarantine'] for x in raw)} 席。F3611 题面数字 2013 触发年份规则，8 席材料均被隔离，保留空注入。")
add('\n|领域|池内可用|实筛|未解入组|按观察比例估计正式所需筛题|\n|---|---:|---:|---:|---:|')
estimate=0
for j,d in enumerate(DOM):
    candidates=[x for x in plan if x['domain']==d]
    screened=sum((out/x['id']/'prefix/snapshot.json').exists() for x in candidates)
    need=screened*(37+int(j<2))/counts[d]
    estimate+=need
    add(f'|{d}|{len(candidates)}|{screened}|{counts[d]}|{need:.1f}|')
add(f'\n按 38/38/37/37 分配约需筛 {estimate:.1f} 题。样本为按序停止抽取，后部题目难度可能变化。')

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
put(out/'wins.json',detail)
add('\n席 1 与新人均按三轮内至少一次通过计。仅新人要求席 1 三轮全未解。r3 尚无交流，r4–5 首胜是时间上符合扩散的候选。T4 全程独立，且笔记组合不同，无法单独识别交流的因果作用。证明依赖列只计内核识别的席 1 后缀引理引用。\n')
add('### 各席首胜轮次\n\n每格依次为席 1 至 4 的首胜轮次，短横线表示未胜。\n\n|题号|T0|T1|T2|T3|T4|\n|---|---|---|---|---|---|')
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
    if a!=ARMS[-1]:scores.append((len(gain)-len(loss),a))
best=max(v for v,a in scores)
add('\n以仅新人晚胜相对 T0 的净增为探索指标，'+('建议优先复测 '+'、'.join(a for v,a in scores if v==best)+f'（净增 {best} 题）。' if best>0 else '没有一类笔记显示正向净增，暂不据此筛掉任何类别。')+'小样本排名不构成因果证据。正式识别需为相同笔记另设关交流对照。\n')
r=[(f,read(f)) for f in out.glob('*/*/*.reply')]
assert len(r)==prefix*8+n*60
suffix=[x for f,x in r if f.parent.name!='prefix']
allx=[x for f,x in r]
def tokens(xs,k='total_tokens'):return sum(x['usage'][k] for x in xs)
t=read(out/'end.json')['end']
elapsed=t-read(out/'clock.json')['start']
dt=t-read(out/'suffix.json')['start']
errors=collections.Counter(str(read(f)['status']) for f in out.glob('*/*/*.try*'))
if n==20:
    add("""
### 新人晚胜复核

- T2 的 F3811 是三类笔记中唯一相对 T0 新增的团队胜题。但席 4 在 r3 已独立提出配方、平方差分解和枚举 19 的因子，r5 成功证明沿用此路线。思路提示值得优先做小规模复测，证据不足以据此扩大实验。
- T3 的 F0493 中，席 3 在 r3 已提出展开求和消去二次项，r5 做出。T4 无交流也由新人在 r5 做出同题，T0 则是席 1 胜。
- T0 的 F0055 中，席 2 从 r3 的奇偶路线转到 r4 的模 3 分类，和席 1 的 r3 提示相似，r5 做出。基线也可能出现同伴学习。
- 上述三份成功证明都没有直接引用其他席的核验引理。文本相似不能区分独立发现和借鉴。T1 仅 12 题有可注入材料，另外 8 题仍按原分组统计。
""")
    add('环境为 Lean 4.33.1、Mathlib v4.33.1。本地缓存解压 8,689 包，1 包此前已解压。冒烟定理 n + 0 = n 只依赖 propext。模型 deepseek/deepseek-v4.1-flash-1214，max_tokens=4096，temperature=0.2，thinking=disabled，套接字超时 180 秒，最多重试两次。\n')
add('## 实测消耗与外推\n')
add(f"{len(r)} 席，平均输出 {tokens(allx,'completion_tokens')/len(r):.1f} tokens。输入 {tokens(allx,'prompt_tokens'):,}，输出 {tokens(allx,'completion_tokens'):,}，总计 {tokens(allx):,}。length 截断 {sum(x['finish']=='length' for x in allx)/len(r):.2%}。API 错误 {sum(errors.values())} 次，重试 {sum(x['attempt']-1 for x in allx)} 次。筛题至结束 {elapsed:.1f} 秒，不含安装和首次 Lean 启动。")
add(f"\n后缀每臂均摊 {tokens(suffix)/(5*n):,.1f} tokens、{dt/(5*n):.2f} 秒并发墙钟。按相同吞吐，750 臂后缀约 {tokens(suffix)*150/n:,.0f} tokens、{dt*150/n/3600:.2f} 小时。含筛题约 {tokens(allx)*150/n:,.0f} tokens、{elapsed*150/n/3600:.2f} 小时。按每百万输入、输出单价 P、Q 估算费用为 {tokens(allx,'prompt_tokens')*150/n/1e6:.3f}P + {tokens(allx,'completion_tokens')*150/n/1e6:.3f}Q，未计缓存折扣。")
add(f"\n按总体入组率预计需筛约 {prefix*150/n:.1f} 题，可用池 256 题，分领域配额可能先耗尽。正式命令（未执行）为 `./run.sh 150`，使用独立目录，沿用原池会包含探针题。独立确认实验应先扩池并排除探针题。\n\n入组顺序 "+', '.join(ids))
s='\n'.join(lines)+'\n'
write(out/'report.md',s)
if n==20:Path('/tmp/dtr_v6_transplant_pilot_report.md').write_text(s)
print(s,flush=True)
