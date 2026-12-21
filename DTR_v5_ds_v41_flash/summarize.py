from estimates import *
import statistics as st
qs=list(map(json.loads,open('probe/audit.jsonl')))
pre=[x for x in qs if x['arm']=='prefix']
suf=[x for x in qs if x['arm']=='on0']
plan=scenario(pre)
put(ROOT/'phase2_scenario.json',plan)
def sums(g,k):return sum(x[k] for x in g)
def rate(g):return f"{sums(g,'solved')}/{len(g)}"
def span(g):return max(x['end'] for x in g)-min(x['start'] for x in g)
def fmt(g,k):return sums(g,k)/len(g)
def calls(g):return sums(g,'n')
def trunc(g):return sums(g,'length')/calls(g)
def mean(g):return sums(g,'completion_tokens')/calls(g)
def detail(g):return f"{sums(g,'completion_tokens'):,} | {sums(g,'total_tokens'):,} | {sums(g,'length')}/{calls(g)} | {span(g):.1f} | {rate(g)}"
raw=list(map(read,Path('probe/calls').glob('*.json')))
api_s=[b['elapsed_ns']/1e9 for b in raw]
peak=active=0
for t,change in sorted([(b['started']+max(0,-v)*b['elapsed_ns']/1e9,v) for b in raw for v in (1,-1)]):
    active+=change;peak=max(peak,active)
def pct(g):return f"{sums(g,'solved')/len(g):.1%}"
estimate=plan['screen']
primary=1680*fmt(suf,'total_tokens')
out_tokens=1680*fmt(suf,'completion_tokens')+estimate*fmt(pre,'completion_tokens')
tokens=primary+estimate*fmt(pre,'total_tokens')
duration=(estimate*span(pre)/36+1680*span(suf)/4)/3600
p=plan['entry']
lines=[]
def add(s):lines.append(s)
classes=collections.Counter(e['full_class'] for f in Path('probe/rounds').glob('*/*.json') for e in read(f)['body']['events'])
assert sum(classes.values())==336 and all(x['status']==200 for x in raw)
pilot=[read(f)['usage'] for d in ('cal','tune','disabled','hot','split') for f in Path(d).glob('*.json')]+[read(f)['usage'] for f in Path('.').glob('check?.json')]+[read(Path('live.json'))['usage']]
add(f"""# DeepSeek v4.1 Flash · DTR v5 Phase 1

**36 题前缀通过 {rate(pre)}，4 个 on0 通过 {rate(suf)}。暂缓正式开跑。** 平均每臂实测输出 {fmt(suf,'completion_tokens'):,.0f}，截断 {trunc(suf):.2%}。没有测另外九臂，无法从本次数据识别十臂全败率。

## 1　接口和参数

POST /chat/completions 返回 HTTP 200，模型 {api.MODEL}。探活输入 33、输出 18、其中推理 16、合计 51。usage 返回 prompt_tokens、completion_tokens、total_tokens、prompt_tokens_details.cached_tokens，开启思考时有 completion_tokens_details.reasoning_tokens。未见独立 prompt_cache_hit_tokens。按供应端 completion_tokens 计含推理输出，不重复相加。上限 8 的测试返回 length，输出 8、推理 10，截断时子计数不可靠。

4 路短探活均成功。探针线程池上限 12，实测最多 {peak} 个请求重叠，336 份 HTTP 200 回执，未见 429。单次 API 平均 {st.mean(api_s):.1f} 秒，P95 为 {st.quantiles(api_s,n=100)[94]:.1f} 秒。未测服务上限。温度 0、0.2、0.6 均能提交，无法确认后端实际采样温度。

|校准条件|调用|平均输出|截断|
|---|---:|---:|---:|""")
for d,label in [('cal','low，4096，0.2'),('tune','三种推理预算试探，3072'),('disabled','关闭思考，4096，0.2，单消息'),('hot','关闭思考，4096，0.6，单消息'),('split','关闭思考，4096，0.2，双消息')]:
 g=list(map(read,Path(d).glob('*.json')))
 add(f"|{label}|{len(g)}|{st.mean(x['usage']['completion_tokens'] for x in g):,.1f}|{sum(x['finish']=='length' for x in g)}|")
add(f"""
选用 max_tokens=4096、temperature=0.2、thinking.type=disabled，省略 reasoning_effort。low 的 12 次全部空正文。thinking.budget_tokens=1024、minimal 和 reasoning.max_tokens=1024 各 3 次均截断。双消息校准还轮换了席位，不能把差异单独归因于消息格式。

## 2　输出和总量

|模型和范围|输出/席|输出/12 席|总量/12 席|截断|
|---|---:|---:|---:|---:|
|Step-5 low，V3 主块 1500 臂|1312|15,745|31,504|约 4.4%（给定基线）|
|Astra 6.3 low，V4 主块 720 臂|1157|13,884|146,420|未复核|
|DeepSeek，前缀 288 席按 12 席换算|{mean(pre):,.0f}|{mean(pre)*12:,.0f}|{fmt(pre,'total_tokens')*1.5:,.0f}|{trunc(pre):.1%}|
|DeepSeek，实跑 4 臂|{mean(suf):,.0f}|{fmt(suf,'completion_tokens'):,.0f}|{fmt(suf,'total_tokens'):,.0f}|{trunc(suf):.2%}|

V4 的 total_tokens 含 CLI 上下文和缓存输入，不能按相同费用解释。V5 全探针 336 席平均输出 {mean(qs):,.1f}，总用量 {sums(qs,'total_tokens'):,}。前缀墙钟 {span(pre):.1f} 秒，后缀墙钟 {span(suf):.1f} 秒，不含冷启动和校准。另计 {len(pilot)} 次探活及校准，整个 Phase 1 共 {sums(qs,"total_tokens")+sum(x["total_tokens"] for x in pilot):,} token。

12 席均值目标为 12,000–19,200，4 臂中有 {sum(12000<=x["completion_tokens"]<=19200 for x in suf)} 臂落入该区间。单臂样本量过小，无法据此承诺逐臂等预算。

|on0 题号和来源|含推理输出|总量|截断|含核验秒数|解出|
|---|---:|---:|---:|---:|---:|""")
for x in suf:add(f"|{x['id']} {x['source']}|{detail([x])}|")
add(f"""
## 3　前缀通过题数

|题源|alg|num|dis|fun|总计|通过率|可用候选|
|---|---:|---:|---:|---:|---:|---:|---:|""")
for s in SOURCES:
 g=[x for x in pre if x['source']==s]
 add('|'+s+'|'+'|'.join(rate([x for x in g if x['domain']==d]) for d in DOM)+f"|{rate(g)}|{pct(g)}|{plan['capacity'][s]}|")
add(f"""
每题固定 2×4 席，未提前停止。三源均从 V4 已筛选题中分层抽取，非原库随机样本。后缀取各源首道未解题，再按冻结顺序补一题。每题运行 3×4 席。通过需 Lean 4.33.1 核对类型、证明和标准公理，拒绝占位符。未交或被安全检查拒绝的证明不算通过。336 席中，主证明通过 1 席，策略报错 205 席，语法错误 26 席，安全检查拒绝 98 席，空证明 5 席，资源限制 1 席。唯一通过的是 V4M049 第 2 轮第 4 席，类型哈希 3174062526，公理为 propext、Classical.choice、Quot.sound。实跑 1 个答案核验进程，另有 1 个静态检查进程在启动阶段重叠。4 臂来自代数 3 题、数论 1 题。

## 4　150 题与 18 组重测

V4 已筛 140 题加 V3 的 407 道 FormalMATH，547 条均通过静态类型检查，按 Lean 类型哈希去重无冲突。剔除探针及校准 48、参数解析或盲化不合规 29，剩 **470**，四领域依次 122、114、113、121。仅计已复核子集，未穷尽原库，未证明语义去重。整体未解率至少 31.9% 即可筛够。按实测外推约 {sum(plan['capacity'][s]*plan['rates'][s] for s in SOURCES):.0f} 道未解，预计多 {sum(plan['capacity'][s]*plan['rates'][s] for s in SOURCES)-150:.0f} 道。FormalMATH 有大量 V3 题，跨池外推可能偏差很大。

**历史情景配比**为 miniF2F {p['miniF2F Test']}、FormalMATH {p['FormalMATH']}、PutnamBench {p['PutnamBench']}。每个二席重置组合分配 25 题，其中 3 题完整重测。以各源未解率 Wilson 95% 下界估算容量，优先避免超额，再最小化历史加权全败率与 40% 的距离，同分取筛选量较少者。V4 分源全败为 0/2、13/30、18/40，该组合历史代理值 {plan['proxy']:.1%}。V3 整体为 54/150。V4 记录来自已完成主块，未据此宣称官方终审通过。

另一个保留三源的情景是 miniF2F 8、FormalMATH 118、PutnamBench 24，历史代理为 {(118*13/30+24*18/40)/150:.1%}。若该组合的 FormalMATH 全败率比 V4 高 10 个百分点，整体就会升至 {(118*(13/30+.1)+24*18/40)/150:.1%}。这些数值描述假设变化，不是 DeepSeek 的十臂实测。

**不能保证进入 35%–45%。** 前缀失败只确定入组资格，on0 失败仍可能被其他臂解出。尤其 miniF2F 的历史分母仅 2。建议先在独立样本测完整十臂，纳入更易的原库题，再冻结配比。当前方案仅供复核，不自动开跑。

按筛约 {estimate:.1f} 题、主块与重测共 1680 臂（20,160 席）线性外推，后缀 {primary:,.0f} token，连筛选约 **{tokens:,.0f} token**，其中输出 {out_tokens:,.0f}。沿用实测前缀并发和后缀逐臂串行约 {duration:.1f} 小时。脚本支持 3 题并发，若后缀理想三倍加速则约 {(estimate*span(pre)/36+1680*span(suf)/12)/3600:.1f} 小时。两者都是情景值，受机器负载和 4 臂样本影响。

## 5　就绪状态

十臂及重测脚本已搭建，通过离线掩码和请求构造检查，未实跑完整十臂。V5 沿用 V4 主块协议与 WorkerExact，公卡按 V4 字符计量，V3 采用 cl100k_base。V5 采用双消息 HTTP，不带 V4 CLI 前导和 V3 配对种子。三版无法声称逐项完全相同。**Phase 2 未启动，不建议直接开跑。**
""")
msg='\n'.join(lines)
write(ROOT/'PHASE1.md',msg)
api.report.write_text(msg)
print(msg)
