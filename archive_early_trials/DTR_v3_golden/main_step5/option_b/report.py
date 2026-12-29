from pathlib import Path as P
import json,hashlib,sys,math,os
def offline(event,args):
 if event.startswith('socket.') or event in ('subprocess.Popen','os.system','os.posix_spawn'):raise RuntimeError('offline')
sys.addaudithook(offline)
B=P('option_b');R=P('recovery_22482');U=R/'candidate_rebuilt'
def read(f):return json.loads(P(f).read_text())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
d=read(B/'results.json');o=d['outcomes'];A=d['arms'];M=o['main'];F=o['flip']
assert read(R/'OutcomesPartial.json')['first_sha']==d['binding']==read(R/'OutcomesPartial.json')['second_sha']
assert sha('DISPATCH_STOPPED')=='2fa541e133c92ce57f8116c122cb55d45751e2a58dce2d4366d4e2cc7fcf674a' and not P('MAIN_STEP5_CLOSED').exists()
def pub(n,x):
 p=P('../'+n+'.md');old=B/'previous'/p.name
 assert old.is_file() and not p.is_symlink() and sha(old)+'  '+str(p) in (R/'SHA256SUMS').read_text()
 t=B/(n+'.pending');t.write_text(x.strip().replace('§',chr(96))+'\n');os.replace(t,p)
def tab(h,rows):
 out=[h.split('|')];out.append(['---']+['---:']*(len(out[0])-1));out.extend(rows)
 assert all(len(z)==len(out[0]) for z in out)
 return '\n'.join('| '+' | '.join(map(str,z))+' |' for z in out)
def pct(x):return f'{x*100:.2f}%'
def ci(v):return f"{v['estimate']*100:+.2f} [{100*v['lo']:.2f}, {100*v['hi']:.2f}]"
def cmp(a,j):
 ref=a[:-1]+str(j)
 return '基准' if a==ref else ci(next(z for z in d['paired'] if z['arm']==a and z['ref']==ref))
def fig(i,name):
 t='main_step5/figures/option_b_'+i
 return f'![{name}]({t}.png)\n\n[图 {i[:2]} 矢量 PDF]({t}.pdf)'
def rate(x,y):return f'{x}/{y} · {pct(x/y)}' if y else '—'
m=d['mechanism'];K=d['knowledge'];s=d['strategy']
def cont(v,g):return rate(v[g+'_same'],v[g+'_comparable'])
def both(g):return rate(sum(t[g+'_same'] for t in s),sum(t[g+'_comparable'] for t in s))
def kn(a,l):
 t=K[a][l];return f"{t['accessible']}/{t['groups']}",rate(t['used'],t['accessible']),t['full']
e={t['arm']:t for t in d['efficiency'] if t['mode']=='full'};z={t['arm']:t for t in d['efficiency'] if t['mode']=='deploy'}
assert list(e)==list(z)==A and len(A)==10
def money(t):return f"{float(t['cash_cny']):.4f}"
def total(t,k):return sum(float(y[k])for y in t.values())
def save(k):return pct(1-total(z,k)/total(e,k))
def fm(t,*ks):return [f'{t[k]:,}'for k in ks]
def eff(t):return [f"{t[k]:.2f}" for k in ('per_million_total','per_million_output')]+[f"{t['per_cash_yuan']:.3f}"]
domain=[('alg','代数与不等式'),('num','数论'),('dis','组合与离散'),('fun','函数与分析')]
cap=d['caps']
assert [y['cap']for y in cap[:4]]==[14999,22499,29999,37499]
def diff(v):return f"{v['estimate']*100:+.2f}"
h=f"""
# DTR v3 · step-5 主实验正式揭榜

**方案 B ｜ 主实验 150/150 题、1,500 臂完整 ｜ 重复实验 15/18 块完整、150 对 ｜ 派发已停止**

## 一分钟读懂

- **这批题里，保留四个人的进展最划算。** 关通信全留 §off0§ 解出 62 题，开通信全留 §on0§ 解出 61 题，仅差 1 题。这里的“换人”指清掉该席的私有工作记录，模型、角色和冻结公板都保留。现有证据不足以判定两个全留方案谁在新题上更强。
- **没有证据支持固定换两个人更好。** 开通信半清 §on2§ 解出 54 题，比全留少 7 题，比全清少 2 题。事前约定的主检验 p = {o['primary']:.6f}，未达到 0.05。也不能据此断言半清显著更差。
- **同伴会用彼此的引理，但团队净增益很小。** 五种重置量等权，开通信比关通信多 6 个成功题臂，平均高 0.80 个百分点，95% 区间从 −1.87 到 +3.47 个百分点。开通信清一席的净增益最大，仍有明显不确定性。
- **部署时可以优先试全留、按轮早停。** §off0§ 每百万总 token 解出 13.37 题、每元解出 1.245 题。合并十档回放，在第一个成功轮结束就停，解题结果不变，节省 {save('total_tokens')} 总 token 和 {save('cash_cny')} 分摊费用。比较范围仅为入组题的后缀。

[验收范围](main_step5/OPTION_B_ACCEPTANCE.md) · [事前协议](main_step5/PROTOCOL.md) · [数据表](main_step5/option_b/tables/) · [Stage 3 冻结稿](STAGE3_PRIOR_PLAN.md)

## 1　哪些题进入了实验

320 题先各跑两轮，每轮四席同步。前缀已解 113 题，未解 207 题，按事前顺序和配额选 150 题。代数未解仅 37 题，按规则从离散类补 1 题。以下推断限于这批前缀未解的入组题。54 题十档全败（36.00%），77 题有胜有负，19 题全胜。十档合计 554 个成功题臂，覆盖 96 道不同题。

{tab('领域|前缀题|未解|入组|十档全败|十档全胜|on0|on2|on4|off0',[[name]+[d['domain'][key][v] for v in ['n','eligible','selected','dead','full','on0','on2','on4','off0']] for key,name in domain])}

每道题从同一个两轮快照分出十个独立后缀。§on§ 从后缀第 2 轮起读上一轮三张新同伴卡，§off§ 仍能读冻结公板。数码 k 表示重置几席。各档按同一排列依次多清一席，六种半清席位对各出现 25 次。题内角色固定，块内同题、同轮、同席配对种子，重复块用独立种子。模型 step-5，low，4096，温度 0.2。每臂均跑满 3 轮共 12 席次，任何一席给出经核验的整题证明就记团队获胜。辅助引理单独通过不计胜。

## 2　十档战绩和唯一主检验

每档分母均为 150。差值取本档减同一通信条件的端点，单位为百分点。方括号为按题整行重抽的 95% 百分位区间，供描述比较，未作十档同时覆盖校正。

{tab('档位|胜题|成功率|相对全留 [95% 区间]|相对全清 [95% 区间]',[[a,M[a],pct(M[a]/150),cmp(a,0),cmp(a,4)] for a in A])}

**事前假设要求 on2 同时胜过 on0 和 on4。** 在同题胜负不同的 n 对中，以 w 表示仅半清获胜的题数。单侧精确 McNemar 取二项分布 Bin(n, 0.5) 的右尾 P(X ≥ w)。两次比较取较大 p 值作交并检验。

{tab('比较|仅半清胜|仅端点胜|同胜或同败|配对差 [95% 区间]|单侧 p',[[f'on2 − on{j}',*v[:3],cmp('on2',j),f'{v[3]:.9f}'] for j,v in o['exact'].items()])}

$p_{{20}} = {o['exact']['0'][3]:.9f}$，$p_{{24}} = {o['exact']['4'][3]:.9f}$，**$p_{{\\mathrm{{primary}}}} = \\max(p_{{20}},p_{{24}}) = {o['primary']:.9f}$**。两个点估计均朝相反方向，主假设未获支持。观察到的最高成功率也没有经过独立选优验证。

{fig('01_dose','十档成功率和同剂量通信差')}

## 3　开通信到底改变了什么

开通信合计 280/750，关通信 274/750。先对每题的五档差值取平均，再按 150 道题统计，得到 **{ci(d['commmean'])} 个百分点**。不能把 750 次比较当成独立题。在 k = 2、3、4 时总分各自持平，但两边解出的题不同。

{tab('重置席数 k|仅开胜|仅关胜|净增题数|开减关，百分点 [95% 区间]',[[i,t['plus'],t['minus'],t['plus']-t['minus'],ci(t)] for i,t in enumerate(d['same_k'])])}

通信交互 Γ 衡量开通信后，内点 k 相对端点 j 的优势改变了多少。逐题计算 $(Y_{{on,k}}-Y_{{on,j}})-(Y_{{off,k}}-Y_{{off,j}})$。每次整行有放回抽取 150 题，重复 20,000 次，PCG64 种子 20261215。双侧 p 值用中心化偏差绝对值大于等于实测绝对值的次数加一后除以 20,001，再对六项做 Holm 校正。最后一列另将完整复跑题的两次结果先平均，供敏感性检查。

{tab('交互|主实验百分点 [95% 区间]|原始 p|Holm p|同题先平均 [95% 区间]',[['Γ'+j,ci(v),f"{v['p']:.5f}",f"{v['holm']:.5f}",ci(o['gamma_avg'][j])]for j,v in o['gamma'].items()])}

六项区间都跨零，校正后均未显著。没有足够证据表明通信专门改善了某个中间重置量的效果。

## 4　为什么个别席进步，整题反而少赢

### 保留席、救回与丢失

每席三轮内至少一次证通整题记为 1。保留席溢出 $S_k^{{\\text{{keep}}}}$ 比较本档未重置席与全留时同一席的胜负，按题聚类重抽。救回指两个端点都败而内点胜，丢失指至少一个端点胜而内点败。表中分别以两个端点都败、至少一个端点胜的题数作分母。

{tab('档位|保留席数|新增胜席|丢失胜席|溢出百分点 [95% 区间]|救回|丢失',[[t['arm'],t['hold'],t['Splus'],t['Sminus'],ci(t),str(t['R'])+'/'+str(t['bothfail']),str(t['L'])+'/'+str(150-t['bothfail'])]for t in m])}

on2 的 300 个保留席中有 25 席转胜、22 席转败，净增 3 席。多席可能解出同一题，所以净增席次不会一一变成新增胜题。它救回两端都没解出的 4 题，同时错过至少一端解出的 25 题。两项相减对应的是与端点并集的差距。off3 的保留席下降 8 个百分点，属于多项探索性观察之一。

### 把席位组合与实际表现分开看

构造参照 C，将保留席在全留时的结果和重置席在全清时的结果合在一起，任一席胜就记 C 胜。对任一端点 j，$Y_k-Y_j=(C-Y_j)+(Y_k-C)$。下面都按题数合计。C 是事后参照，不能据此断定相互协作的因果效应。

{tab('档位|C 胜题|C − 全留|C − 全清|仅本档胜|仅 C 胜|本档 − C|本档 − 全留|本档 − 全清',[[t['arm']]+[t[k]for k in ['C','comp0','comp4','gain','harm','net','d0','d4']]for t in m])}

on2 的 C 与全留同为 61 题。实际半清比组合参照多赢 8 题、少赢 15 题，净少 7 题。

### 私有知识能否保住、是否真的被使用

在同题内按命题归组，剔除冻结公板已有命题后得到 91 组，进一步排除历史公开命题后仍为 91 组。严格层再排除一步可证或测试结果不确定的命题，余 62 组。只要至少一个持有席被保留就算可访问。后续通过的证明项中直接或传递依赖该命题、且推进到不同命题或整题，才算实用。同命题的重复证明不计。实用率以可访问组为分母，破折号表示分母为零。末两列统计后缀新同伴引理的依赖边及其中通向整题的边。

{tab('档位|可访/91|实用/可访|用于整题的组|严格可访/62|严格实用/可访|严格整题组|新增边|其中整题边',[[a,*kn(a,'outside'),*kn(a,'strict'),K[a]['edges']['new'],K[a]['edges']['new_full']]for a in A])}

开通信五档共记录 453 条新同伴依赖边，其中 166 条用于整题证明。关通信五档均为零。依赖边可以集中在同一道题上，不能把边数理解成额外解出的题数。

### 策略延续与多样性

前缀末轮和后缀首轮都能识别策略族时，才比较同席首个策略族是否一致。保留席合计 **{both('keep')}**，重置席 **{both('reset')}**。这是按标签衡量的延续程度，无法直接证明方法优劣。每档 450 个四席轮次，集中轮要求至少三席有标签且所有已标注席同族。错误复现计同席相邻两轮后缀的相同非空错误。共 792/18,000 席次截断（4.40%）。

{tab('档位|保留席同族/可比|重置席同族/可比|平均族数/轮|集中轮/450|错误复现次数|截断/1,800',[[t['arm'],cont(t,'keep'),cont(t,'reset'),f"{t['families']/450:.2f}",t['collapsed'],t['repeat_error'],t['truncated']]for t in s])}

{fig('03_mechanisms','保留席、救回与丢失、知识及策略延续')}

## 5　重复稳定性只看 15/18 个完整块

预定 18 道重复题。M147、M217、M293 分别只保存了 5、2、1 个完整重复臂。方案 B 排除这三题的全部复跑数据，三题原始主块照常保留。其余 15 题 × 10 档共 150 对，**8 对败转胜、14 对胜转败，合计 22/150（14.67%）**。M055 一题贡献 8 对翻转。十档共享题目，独立重复题数只有 15，不能按 150 个独立样本估精度。

{tab('档位|首跑胜/15|复跑胜/15|败转胜|胜转败|翻转率|同题先平均后成功率',[[a,*[F[a][k]for k in ('first','second','up','down')],pct(F[a]['flip']/15),pct(F[a]['averaged_twice']/300)]for a in A])}

敏感性分析对这 15 题先平均两次结果，另 135 题取首跑，每题仍占 1/150。on2 相对 on0 为 {ci(o['primary_avg']['0'])} 个百分点，相对 on4 为 {ci(o['primary_avg']['4'])} 个百分点。两项方向不变。该分析不替代首跑的精确主检验。

{fig('04_repeats','15/18 完整重复块的逐题翻转矩阵')}
"""
h+=f"""
## 6　同样次数、同样 token、首次成功即停

### 跑满三轮的后缀成本

每档 150 题 × 12 席次。表中列出每档合计和单题单臂均值。输入由未缓存与命中缓存组成。供应端输出已包含推理，计算总量和输出效率时只计一次。费用按结算窗口的实扣和用量分摊，显示值四舍五入。共享前缀及复跑均不计入十档后缀对比。

{tab('档位|未缓存输入|缓存输入|输出含推理|其中推理|总 token|费用（元）|平均 token/臂|元/臂',[[a,*fm(t,'uncached','cached','completion_tokens','reasoning_tokens','total_tokens'),money(t),f"{t['total_tokens']/150:,.1f}",f"{float(t['cash_cny'])/150:.4f}"]for a,t in e.items()])}

{tab('档位|题/百万总 token|题/百万输出含推理|题/元|本地可见输入|本地可见输出',[[a,*eff(t),*fm(t,'cl100k_input','cl100k_output')]for a,t in e.items()])}

按总 token 和费用看，off0 样本效率最高。按输出含推理看，on0 为 27.83 题/百万，略高于 off0 的 27.74。最后两列仅用 cl100k_base 计算可见正文，不能替代供应端计量。[逐题逐臂明细](main_step5/option_b/tables/primary_arms.csv)与[效率表](main_step5/option_b/tables/efficiency.csv)保留完整精度，后者还列出再加一次推理的字面算法供查错。

### 四档等实耗 token 截断

以 on0 的单题总 token 中位数 29,999.5 为基准，比例乘积向下取整。逐题按顺序纳入累计实耗未超上限的完整四席轮次。第一轮已超限也留在分母中计未解。每格为胜题数与成功率，分母仍是 150。125% 也可能容不下三轮。这是回放，不能预知下一轮实际用量。

{tab('档位|50% · 14,999|75% · 22,499|100% · 29,999|125% · 37,499',[[a]+[f"{v['solved']} · {pct(v['rate'])}"for v in cap if v['arm']==a] for a in A])}

50% 和 125% 上限下 on0 分别赢 34 和 61 题。75% 和 100% 下 off0 分别赢 47 和 57 题。四个上限下，领先者都保留了四席状态。

{fig('02_tokens','四档等实耗截断与单位资源效率')}

### 科研跑满与部署早停

部署回放在首次整题通过的同步轮结束时停止，同轮四席全部计费，未解题跑满。两种方式均保留 554 个成功题臂。表中费用单位为元。

{tab('档位|跑满总 token|跑满费用|早停席次|早停总 token|早停输出含推理|早停费用|节省费用比例',[[a,f"{e[a]['total_tokens']:,}",money(e[a]),*fm(t,'calls','total_tokens','completion_tokens'),money(t),pct(1-float(t['cash_cny'])/float(e[a]['cash_cny']))]for a,t in z.items()])}

|口径|席次|总 token|输出含推理|分摊费用（元）|
|---|---:|---:|---:|---:|
|跑满三轮|18,000|47,256,495|23,617,076|525.0297|
|首胜即停回放|15,432|42,074,935|21,929,301|479.6350|
|可省|2,568|5,181,560|1,687,775|45.3947|

## 7　四层审计、账面余额和事故边界

**最后稳定账面余额为 4,011.0412 元**，读数时间为 2026 年 12 月 16 日 18 时 57 分 13 秒（北京）。本次发布使用[历史计量记录](main_step5/recovery_22482/LastMeterObservation.json)，全程离线，未查询实时余额。

当日约 17 时 28 分至 17 时 32 分，主 SQLite 账本、写前日志、执行日志与两处断点从原路径消失，原因未明。150 个首跑主块此前均已跑满。5,618 个完整轮次对应 22,472 席。目录名中的 22,482 是有条件估算，不能当成逐席回执数。按用户批准的方案 B 停采三块，未把缺失填败或补胜。原[事故记录](main_step5/RECOVERY_STATUS.md)保留当时的盲审状态。本次解除盲审以[方案 B 验收说明](main_step5/OPTION_B_ACCEPTANCE.md)为准。

1. **输入隔离。** [设计复查](main_step5/recovery_22482/DesignVerified.json)及[请求重建](main_step5/recovery_22482/audit/replay.json)覆盖 22,472 席的请求指纹、快照、角色、掩码和私有状态。9,956 个关通信席均无新增同伴卡。重建仅用主池声明和实验历史，无本地参考证明。另有 [6,073 条回复正文](main_step5/recovery_22482/ContentPartial.json)能逐字匹配事故前哈希。请求重建、正文复原和原始网络回执的覆盖范围不同。
2. **计量与重试。** [历史导出](main_step5/recovery_22482/FinancePartial.json)含 22,214 有效席、693 个结算窗口，另有 98 次失败，含 429 共 8 次、503 共 71 次、403 共 8 次、无 HTTP 状态 11 次。最后一次对齐至 22,471 席时累计失败 107 次。末段缺逐笔记录，无法给全程重试率。主实验 18,000 有效席在旧导出里全齐，4,500 个同步轮次的用量及分摊与逐臂表吻合。
3. **洁净 Lean 核验。** 沿用恢复期 [Lean 4.33.1 复编证据](main_step5/recovery_22482/PositiveAuditPartial.json)。整题证明 2,463 份、辅助引理 9,216 份，合计 **11,679/11,679** 通过。声明哈希、类型和内核定义等价均匹配，另复验 5 个上下文敏感目标。无 sorry、admit，公理仅 propext、Classical.choice、Quot.sound。[分层复验 422 项](main_step5/recovery_22482/NegativeAuditPartial.json)无改判。[逐字可恢复的 4,232 个失败动作](main_step5/recovery_22482/ExtendedFailureReview.json)均一致，其中实际 Lean 重验 3,647，空提交 453，安全筛查 132，含分层样本中的 248 项。两批有重叠，不能相加。本轮未启动 Lean。
4. **双路统计。** [150 主块与 15 完整复跑的 400 项](main_step5/recovery_22482/OutcomesPartial.json)双路零差异，本次重建结果再次匹配两份封存摘要。[历史复算 2,041 项](main_step5/recovery_22482/RecoveredStatistics.json)加[知识复算 500 项](main_step5/recovery_22482/KnowledgePartial.json)共 **2,541 项零差异**，另有 [128,750 项资源校验](main_step5/recovery_22482/ResourcePartial.json)零差异。历史逐席资源支持 150 主块与 13 个完整复跑，故十档费用只报 150 主块。胜负和翻转用全部 15 个完整复跑。

[两路账面合计](main_step5/recovery_22482/TwoAggregatePaths.json)一致。计量范围包含前缀、主块、复跑及停发前部分执行。未缓存输入 12,223,301，缓存命中 16,167,808，输出 30,246,442（其中推理 13,907,349），总计 **58,637,551 token**。其中 938,059 token 缺逐席导出。账面增量 668.7168 元，扣去期初结转 0.5025 元，项目观察增量 **668.2143 元**。它包含主后缀 525.0297 元，不能再相加。末段无法逐笔还原，以上为最后已观察金额。

## 8　复核入口

[逐题胜负](main_step5/option_b/tables/outcomes.csv) · [全配对差](main_step5/option_b/tables/paired.csv) · [交互](main_step5/option_b/tables/interactions.csv) · [翻转矩阵](main_step5/option_b/tables/flip_matrix.csv) · [截断明细](main_step5/option_b/tables/equal_tokens.csv) · [机器可读汇总](main_step5/option_b/results.json) · [本版 SHA-256](main_step5/option_b/SHA256SUMS)

§DISPATCH_STOPPED§ 保持有效。未签发 §MAIN_STEP5_CLOSED§。本轮 StepThesis 调用 0 次，Lean 重编 0 次，Stage 3 留出题访问 0 道。Stage 3 策略仅用主池离线估计，须另行授权。
"""
for which,mode in [(e,'full'),(z,'deploy')]:
 q=read(R/'ResourcePartial.json')['main_suffix_only'][mode]
 assert all(abs(total(which,k)-float(q[k]))<1e-7 for k in ('cash_cny','calls','total_tokens','completion_tokens'))
pub('MAIN_STEP5_REPORT',h)
pr=read(U/'prior.json');v=read(U/'validation.json');pol=read(U/'policy.json');a3=pr['choices'];cases=v['policy'];position=pr['positions']
assert len(position)==80 and pr['authorization']=='PENDING' and not v['heldout_access'] and not v['training_repeats']
assert sha('control/DECISIONS.md')==pr['method']==pol['contract'] and pol['script']==sha('src/control.py')
assert pr['learner']==sha(U/'policy.json')==v['model']
assert all(len({tuple(x['draw']) for x in position[j:j+6]})==6 for j in range(0,78,6))
folds={k:[t for t in d['folds']if t['policy']==k] for k in a3}
for a,g in folds.items():
 assert sum(t['n']for t in g)==150 and sum(t['wins_on_matches'] for t in g)==cases[a]['solved_on_matches']
 for k in ('dr','ips'):assert math.isclose(sum(t['n']*t[k]for t in g)/150,cases[a][k],abs_tol=1e-12)
def cvrow(a):
 q=cases[a]
 return [a,rate(q['matched'],150),rate(q['solved_on_matches'],q['matched']),f"{q['ess']:.2f}",pct(q['predicted']),pct(q['ips']),pct(q['dr'])]
def dist(a):
 q=cases[a];return [a,*q['k_counts'],q['triggered'],f"{q['mean_k']:.3f}"]
u=pol['weights'];assert len(u)==26
labels=['两轮未尝试整题的比例','两轮长度截断的比例','首轮非空错误在次轮重现','次轮有策略族且有同伴同族','任一轮有已证且当轮未共享的引理','次轮无策略族','首轮有动作且两轮动作一致']
budget=d['budget'];pre=d['prefix_unit'];arm=d['arm_unit']
plan=f"""
# Stage 3 冻结计划｜选择清谁、何时清、清几席

**方案 B 揭榜后定稿 · 待单独批准 · 留出题访问 0/80 · 本次费用 0 元**

## 1　主池离线结果

先给决策结论。**保留全留基线，检验联合控制能否胜过随机半清。** 联合控制折外增广估计 42.22%，比随机半清高 6.22 个百分点，比全留高 1.56 个百分点。它只在 47/150 题触发，主要选全留或清一席。差距仍需独立实跑。Whom 只有 25 题能匹配，估计不稳。没有因为看到结果而更换比较对象或阈值。

### 五折交叉验证

仅用 150 道首次主块的开通信记录。每题有五个已观测行动，合计 750 条。每 12 个连续入组位置为一随机化块，尾块保留，按预锁块序分成五折，同一题与同一块均不跨折。训练集依次为 114、120、114、126、126 道，测试集依次为 36、30、36、24、24 道。重复、探针、留出题均未参与。每个验证题只用其余折的拟合系数打分。2,400 个折外行动得分形成 900 个策略决策，750 个已观测行动的 Brier 均方误差为 {v['validation_brier']:.6f}。

{tab('策略|匹配题/150 · 匹配率|匹配题胜/匹配题 · 胜率|有效样本量|折外平均预测|逆概率 IPS|增广 DR',map(cvrow,a3))}

“匹配”要求选中行动与该题实际跑过的席位集合完全相同。上表的匹配率用 matched/150。原始 validation.json 中的 match_rate 实为匹配题中的胜率，见第三列。Keep、Reset4、Random2、When 均可逐题回放。Whom 和 Control 需要估计未观测行动的平均表现，不能把 DR 当作实际解题数。

**分折结果**　每格为折外 DR 与实际匹配题数。总估计按题加权。

{tab('策略|第 1 折 · 36|第 2 折 · 30|第 3 折 · 36|第 4 折 · 24|第 5 折 · 24',[[a]+[f"{pct(t['dr'])} · {t['matched']}"for t in folds[a]]for a in a3])}

对于 Whom、Control，匹配时权重 $w=\\binom{{4}}{{k}}$，不匹配时为 0。四个可回放策略权重为 1。令 q 为折外预测，Y 为观测胜负。IPS 取 $wY$ 的均值，DR 取 $q+w(Y-q)$ 的均值，有效样本量为 $(\\sum w)^2/\\sum w^2$。未匹配题的残差项为零。第三折 Whom 仅匹配 9 题且均败，增广估计 −31.10%。这是加权估计受少数观测影响而越界，保留原值，不解释成负成功率。

{tab('策略|清 0|清 1|清 2|清 3|清 4|触发题数|平均清席数',map(dist,a3))}

[逐折明细及 IPS](main_step5/option_b/tables/cv_folds.csv) · [逐题决策](main_step5/recovery_22482/candidate_rebuilt/decisions.csv) · [五折模型](main_step5/recovery_22482/candidate_rebuilt/validation.json) · [冻结约束](main_step5/control/DECISIONS.md)

## 2　固定打分和行动规则

在两轮四席前缀结束且整题仍未通过时，只做一次决策。按既有解析器从每席两次输出取七个特征，最后五个取 0 或 1。禁止读题源、编号、领域、参考证明、后缀或留出结果作特征。四席向量为 $x_i$，均值为 $m$。候选重置集合 A 大小为 k，令 $c=\\sum_{{i\\in A}}(x_i-m)/2$。将截距 1、m、c、k 等于 1 至 4 的四个指示量、$km/4$ 依次拼接成 26 维向量，内积后取 logistic 概率 q(A)。训练最小化逐行二项负对数似然之和加 4 倍非截距系数平方和。部署固定使用 150 题重拟合的全精度权重，不再拟合。

{tab('特征|定义|均值系数|重置对比系数|清空比例交互系数',[[x,labels[j],*[f'{u[b+j]:.7f}'for b in (1,8,19)]]for j,x in enumerate(pol['features'])])}

截距为 {u[0]:.7f}。清 1 至 4 席相对全留的系数依次为 {'、'.join(f'{x:.7f}'for x in u[15:19])}。展示值仅供阅读。并列先选清席更少者，再按席号字典序。

|策略|冻结动作|
|---|---|
|Keep 全留|不清任何一席|
|Reset4 全清|清全部四席的私有状态|
|Random2 随机半清|清预抽的两席|
|Whom 挑谁换|枚举六个席位对，取 q 最大者，固定清两席|
|When 是否现在换|六个半清概率的均值比全留至少高 0.03 时清预抽两席，否则保持全留|
|Control 联合控制|枚举 16 个集合，最大化 q(A) − 0.005k。最优净分比全留高至少 0.03 才执行，否则全留|

When 仅判断两轮末是否干预。实验没有随机改变干预时点，无法比较提前或延后干预。联合控制的优化范围是这次决策的 16 个候选集合。

## 3　80 题执行与检验

- 另获批准后，严格按封存顺序跑全部 80 题。step-5、low、4096、温度 0.2，四席同步，前缀两轮共 8 次。第一轮独立推导并发思路卡，第二轮读同伴卡并只公开核过且不依赖私有信息的引理。前缀已解者计成功，不分叉。前缀未解者全部入组，不从别处补题。
- 按未解题原顺序依次使用 [prior.json](main_step5/recovery_22482/candidate_rebuilt/prior.json) 中的空白位置 1 至 n，取 draw 和 order。每完整六个位置各覆盖六种席位对一次，各臂循环错序。每题同一冻结快照、角色和配对种子，开通信，六臂独立状态，各自 3 轮 × 4 席，动作相同也必须独立实跑。后缀从第二轮开始读本臂上一轮同伴卡。禁止拼接、提前终止或跨臂共享新信息。
- 主要结局为未解入组题在三轮内是否至少有一份整题证明通过洁净 Lean 4.33.1。三项单侧配对精确 McNemar 分别检验 Whom、When、Control 优于 Random2。只用胜负不一致题的二项右尾，无不一致取 1，三项 Holm 控制族错误率 0.05。全留与全清为描述基线。同时报告配对胜负、按题区间及含前缀已解在内的 80 题端到端成功率。若无入组题则不做后缀推断。未完成执行时披露缺失并暂停正式检验。
- [全精度 policy.json](main_step5/recovery_22482/candidate_rebuilt/policy.json) 的 SHA-256 为 §{sha(U/'policy.json')}§。预抽 prior.json 为 §{sha(U/'prior.json')}§。二者仅含训练参数及顺序位置，不包含留出题面。授权状态沿用 PENDING，后续授权另存于新运行目录。

## 4　费用和停止条件

最后观测余额为 4,011.0412 元，本轮未联网刷新。若有 n 道前缀未解，有效调用为 640 + 72n，最多 6,400 次。主池每题前缀均价 {pre[0]:.4f} 元、P90 为 {pre[1]:.4f} 元，每个三轮后缀臂均价 {arm[0]:.4f} 元、P90 为 {arm[1]:.4f} 元。

|情景|预计人民币|
|---|---:|
|按 207/320 的未解比例及主池均价|{d['estimated']:.2f} 元|
|全部 80 题都分叉，按主池均价|{budget['mean']:.2f} 元|
|全部分叉，按两类 P90 单价相加|{budget['p90_sum']:.2f} 元|
|v2 压力情景|336.00 元|
|6,400 次按 0.105 元预留|672.00 元|

预计约 130–190 元。P90 累加属于压力估算，无法保证未来价格。警戒 800 元、硬上限 900 元。另行授权后先核实可用余额、并行任务及费用归属。按账面增量、未结和在途动态预留，避免重复记账。长输入增提预留。无法隔离其他实验支出或无法保证预算时，停发并先对账。

## 5　可复制给 Codex 的 Stage 3 启动指令

以下文本只供用户决定启动后另行发送。本文件本身不授权调用。

§§§text
我正式批准按 /Users/chen/cc随手做/DTR_v3_golden/STAGE3_PRIOR_PLAN.md 启动独立 Stage 3，预算警戒 800 CNY、硬限 900 CNY。本次仅批准封存的 80 道 stage3_heldout，禁止任何参考解进入模型，禁止主池、探针、重复题和外部实验调用。新建独立 stage3_step5/，所有写入限定在该目录内。main_step5 只读，保留 DISPATCH_STOPPED，绝不启动旧派发器，不改动 v1、v2、v4、探针及封存源文件。不得显示或记录凭证。
先离线核对方案 B 索引、candidate_rebuilt 内 policy.json、prior.json、开发约束与本计划哈希，验证 80 题声明清单及顺序。独立准备 Lean 4.33.1 和匹配的 mathlib，禁止依赖已清理的 runtime_mount。通过声明、解析、正负夹具和六策略决策回归后，冻结代码、掩码、角色、配对种子与计划。仅用封存权重与阈值，不调参。确认无后台资源冲突，能独立计费且资金足额再发首批。
直连 step-5，low / 4096，温度 0.2，至多 3 路错峰、每题 4 席同步。按计划第三节跑 80 题全部两轮前缀。仅未解题按原顺序使用 positions，冻结后分别实跑 Keep、Reset4、Random2、Whom、When、Control 六臂，全部开通信，每臂三轮四席。使用同一题的配对种子和隔离快照，按预抽顺序执行，动作相同也不复用。
每批前后核对 /desk/v2/open/cost，动态预留在途和未结。连续限流降并发并退避，遇 403 或回执归属不明立即停发对账。SQLite 单写事务、幂等回执、逐席独立落盘，每批生成可恢复的一致性备份和哈希，验证备份可读，不重发已成功席。逐席记录未缓存、缓存、输出、推理、总 token、可见 cl100k、费用、耗时、重试。更新盲态进度。
完成后独立重建请求与隔离、核对账单与 token、洁净重验全部通过的整题和引理并抽查失败、双路复算配对检验与 Holm。无 sorry、admit，仅允许 propext、Classical.choice、Quot.sound，声明哈希和内核等价须匹配。报告未解子集及全部 80 题的成功率、策略触发、配对区间、效率与早停回放。验收通过后关闭 Stage 3 入口、断网测拦截、签发独立索引与中文报告，停在 Gate。若证据不全，保留停发状态，报告缺口，禁止伪造完成。
§§§
"""
pub('STAGE3_PRIOR_PLAN',plan)
