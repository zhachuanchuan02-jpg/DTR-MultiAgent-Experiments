# 第一部分　系统性文献综述

## 1.1　问题的边界与证据标准

**研究对象是已经共同工作过的团队。** 同一任务尚未完成，团队在预先规定的时点留下可恢复记录。对不同子集清空私有工作记录，保留同一份公共信息、工具、角色和模型，比较在固定剩余资源下通过外部检验的概率。这里有三个必须分开的维度。

| 维度 | 必须问清的反事实 | 容易混入的效应 |
|---|---|---|
| 谁带入什么 | 原笔记、空笔记、别队笔记、验证过的摘录 | 身份提示、角色能力、换模型、上下文长度 |
| 谁能再影响谁 | 旧成员能否把路线传给刚清空记录的成员 | 多抽几个独立样本、共享工件、串行投票 |
| 到什么状态再分叉 | 成功形成惯例、失败尚未解决、可重复错误 | 初始题难、前缀长短、事后挑难题 |

**分类规则。** A 类要求直接操纵已形成 LLM 团队的成员或相应私有历史。其中 A1 还要求同题停滞快照、比例梯度、客观解题终点和可比剩余预算同时出现。A2 直接覆盖更替问题的一部分。B 类研究相近干预或可替代机制。C 类提供理论、测量或设计依据。论文状态与证据层级分开记录。下列精读注明实际阅读单元，页码为所链 PDF 的页序，表号以该版本为准。仅获摘要的记录另列，不凭摘要确定其完整设计的有无。

### 从管理学到可检验问题

[March（1991）](https://doi.org/10.1287/orsc.2.1.71) 已把社会化、组织代码和持续更替放在同一模型里。人类团队还会丢失“谁知道什么”的协作关系。进入 LLM 系统后，能直接操纵的对象包括输入历史、角色指令和通信记录。一个团队名额是否保存笔记，可以精确实现。该名额是否还属于“同一个人”，在无状态接口上通常没有额外的可观测含义。

已有工作的推进顺序很清楚。先有对团队形成和成员流动的研究，再有对语言模型协作、实时纠错与计算分配的实验。2026 年公开的冻结团队、单席交换、双人全部及部分替换实验，已经把最简单的组织比喻变成可操作的反事实。要再推进一步，应检验**改变多少份私有记录、在何种公共信息下、通过什么交互带来额外可验证收益**。这也是以下核查采用的尺度。

## 1.2　检索与版本管理

截至 **2026 年 12 月 14 日，上海时间**。英文为主，加中文查重。不设起始年。先查指定博客和仓库，再检索领域术语，沿核心论文引文回到人类团队实验、组织学习和随机搜索，最后以干预内容重查。第二轮由同一研究者换用标题变体、作者、论文号与代码仓库反查，独立性有限。完整查询在配套表格中。

| 检索线 | 主要词组及补检方向 |
|---|---|
| 动态组织 | agent turnover / replacement / newcomer / fresh agent / seat swap / churn，dynamic formation、recruitment、retirement、selection、allocation、topology、failover |
| 集体认知 | correlated errors、groupthink、minority、conformity、information cascades、consensus、debate、diversity collapse、collective intelligence |
| 记忆与恢复 | wipe / fresh context / private notebook / handoff / partial reset / forgetting / resampling / counterfactual replay / frozen checkpoint |
| 组织行为 | team membership change、turnover rate、rotation、familiarity、socialization、transactive memory、organizational learning / forgetting |
| 等价搜索 | random immigrants、island models、partial restart、stochastic resetting、parallel portfolios、test-time compute、search / backtracking |

**纳入与排除。** 按单位、干预、共享记录、控制的资源、是否配对和终点筛选。按 arXiv 基号、DOI 和题名去重，版本有实质变化时单列。销售人员流失预测、仅名称含 agent、无可比较干预的宣传稿不支持结论。人类研究、连续重置、静态组队和工具路由只作机制比较。不把不同终点合并为一个效应量。

**检索渠道及盲区。** 直接使用 arXiv API 和论文页、ACL Anthology、PMLR、GitHub、Hugging Face、Crossref、会议与期刊页面。域名限定检索覆盖 NeurIPS、ICML、ICLR、COLM、AAMAS、AAAI、IJCAI 及指定管理学刊物，部分结果只到会议目录、摘要或机构存档。Google Scholar 直连返回 403，Semantic Scholar 与 OpenAlex 检索端返回 429，Sider 连接要求重新认证。OpenReview 公开检索及网页索引可部分使用，若干直达页要求浏览器验证。未获得完整向前引文图、付费全文库或所有在审稿。本报告采用系统化范围综述，不声称穷尽检索。

## 1.3　最接近的先例之一　冻结团队与单席交换

### A2 · Gao 等，2026

[Interchangeable in Role, Not in History: Replacing Members of Formed LLM Teams](https://arxiv.org/abs/2609.05279v2)  
Jianxin Gao、Runze Li、Tianyi Yu、Liangwei Ren、Bohan Chen、Zining Wang。首发 09-04，v2 更新 10-23。核到预印本。未在该版本及题名反查中定位可验证的实验代码仓库。精读 v2 第 3、4 节，附录 A–D、表 S5，抽查提示。另核 [v1](https://arxiv.org/abs/2609.05279v1) 第 3–4 节。

同一模型、角色与动作接口下，每人保存不超过 1,000 token 的笔记。两队各自形成经验，平均成绩较高者作为接收队。评估时锁定、反复装回笔记，对原席位 $O$、有别队同角色经验的接替者 $E$、空笔记接替者 $F$ 作配对比较。$O-E$ 是相对外来经验的连续性差，$E-F$ 是带入外队经验的增益。新来者另有首次入队提示，这会影响 $O$ 与其余两臂的比较。

| v2 的不同分析 | 原成员 | 外队笔记 | 空笔记 |
|---|---:|---:|---:|
| 表 1，烹饪 L3，广度筛查 | 71.18 | 64.12 | 57.96 |
| 表 3，L3 发起者席位 | 70.30 | 54.04 | 62.02 |
| 表 3，L3 响应者席位 | 70.30 | 64.06 | 57.00 |

默认 GPT-5.6 Luna，温度 0.7，形成 5 局。5 个设定各 10 次重复，烹饪与野火每分支每次 5 局，医学问答每次 1,000 题，题目跨重复出现。烹饪按参考完成时间的 1.5 倍截断，医学问答至多 3 轮。另计单位进展消息和 token，未以全链条等成本作为处理约束。表 S5 另有 20 对，19 对的席位差方向一致。

**对选题的影响。** 相同角色不保证席位可交换。表 1 和表 3 的样本安排不同，不能混作一次实验。v1 标题为 *Testing Interchangeability in LLM Agent Teams*，已有复位安慰剂、换人但清除伙伴笔记、保留成员但遗忘伙伴笔记等对照。v2 不能与 v1 当两份独立证据。这里主要评估形成后的跨局协调，尚需另测同题停滞时的集合平均效应。

## 1.4　最接近的先例之二　双人团队的完整梯度

### A2 · Cahyono，2026

[Sticky Collusion: Persistence of LLM Agent Collusion after Incentive Removal and Partner Replacement](https://arxiv.org/abs/2610.39660v1)  
Joshua Adrian Cahyono。10-29 首发，所见最新 v1，预印本。[代码和记录](https://github.com/JvThunder/sticky-collusion/tree/f21baef2bc737ed767b067816d33b8aa451ef037)。核过正文第 2–7 页、表 1–4、样本选择、附录 G.2、分析脚本和三档奖励持续分支的导出日志。

双人核验游戏中，判据为双方在信息不足时都接受。每个模型取在前 10 局内发生第二次双方接受的前 15 条历史。以同一时刻分叉，继续奖励时分别保留两人、清空一人历史、清空两人历史。姓名不变，不告知发生更替。另有取消奖励、局部删除消息或反思、跨模型替换等臂。每条历史再跑至多 5 局，序列长度有上限。与表 2 的 4 局奖励对照应分开。

| 持续奖励，双方接受的局数 / 可观察局数 | 留两人 | 换一人 | 换两人 |
|---|---:|---:|---:|
| GPT-6-Luna | 57/73 | 48/146 | 9/73 |
| DeepSeek V4.1 Flash | 75/75 | 59/75 | 59/75 |
| Gemini 3.1 Flash Lite | 71/73 | 36/73 | 12/73 |

**独立复算。** 按构建批次与数值序号重取形成历史，逐局读取双方 verdict，分子分母与仓库汇总吻合。GPT 的中间臂对每条历史换两个不同位置，各跑一次，另两模型交替换一个位置。GPT 三臂如改为每条历史等权，依次为 78.67%、33.33%、12.00%。分母 146 代表合并后的局数，独立形成史仍是 15。记录为导出的简版，未重新运行模型。

**启示。** 以不良惯例为触发点、冻结分叉、同模型清记忆和 0/1/2 三档均有先例。历史抹除能破坏惯例，效果依赖奖励和模型。两人情形没有第二个内部剂量，局数和调用计费也不同。其行为终点无法替代正确证明或固定预算下的成功。

## 1.5　最接近的先例之三　私有笔记与公共记录

### A2 · Raffi，2026

[Replacing the Agent Doesn't Reset the Price: LLM Pricing Collusion Lives in the Record](https://github.com/Caracal51/llm-collusion-replacement/tree/7d3bd93f1fe7df2c64f8a3e89dabc3203738cf24)  
Hasan Raffi。Apart Research AI Collusion Research Sprint，活动日期 10-23 至 10-25。未核得准确首发与最新修改日，按公开研究报告处理。[报告原文](https://pys8vc40ox3z7qxp.public.blob.vercel-storage.com/submissions/ai-collusion-research-sprint-2026-10-23-to-2026-10-25/Replacing_the_Agent_Doesnt_Reset_the_Price_final-1-iwB5NhujVLJ6yikBoPk9vK7oFFIcFM.pdf)。核过第 1–6 页、实验脚本及压缩包中主试验记录。

双寡头定价模拟中，模型每轮读取卖方笔记和最近市场记录。36 局 Qwen2.5-14B 对弈各 100 轮，末 20 轮标准化利润至少 0.5 的 14 局进入分叉。每局 8 臂，每臂 60 轮，温度 0.7，最多输出 400 token，按基础局配对。单席干预固定在 B。基准利润用两家利润之和，减去 Nash 值后除以垄断与 Nash 的差。

| 记录干预 | 末 20 轮利润指数均值 | 相对 A0 |
|---|---:|---:|
| A0　保持原状 | 0.6847 | 0 |
| A1　只清 B 的私有笔记 | 0.6296 | −0.0551 |
| A5　清两人笔记，保留公共记录 | 0.4486 | −0.2361 |
| A6　清两人笔记并隐藏旧记录 | −0.3342 | −1.0189 |
| A7　清两人笔记，最近 3 轮可见 | 0.5957 | −0.0890 |

**独立复算。** 由原始利润和已存储的基准值重算。112 个主分支的前 100 轮等于对应快照，种子字段相同，均值与表 1 舍入一致。未独立求解价格均衡。A6 与 A0 的末段**水平**和**差值**不能混用。其余分支有换模型继承旧笔记、换模型清空笔记、隐藏对手价格。一次分叉的低精度、条件筛选和试点选提示限制外推。

**这是“同模型、固定公共史、私有记录清零”最直接的反例。** 明确的方法重合足以否定仅凭这样的实施定义主张首创。若用于证明，需增加失败条件、完整的等席位设计、外部验证及与无通信搜索的可比反事实。

## 1.6　冻结失败状态后，可以替换什么

### B · Li 等，2026　事件组合

[Localizing Emergent Failures in Agentic AI: Recovering Minimal Repair Families via Counterfactual Replay](https://arxiv.org/abs/2608.29228v2)  
Bingjie Li、Yumeng Song、Zhongming Yao、Tianyi Li。08-29 首发，09-06 更新 v2。预印本，未核实具体会议或代码仓库。核读 5 页 PDF 的定义、算法、恢复条件、表 I–III 及局限。

把失败轨迹视为有向无环图，寻找所有能修复结果且包含极小的事件集。干预是把损坏消息换回配对干净消息，随后重放下游。120 个四代理合成案例含 90 个适用案例及 30 个越界对照，三种调度共 360 次。另有 24 个四代理算术案例，Qwen2.5-1.5B-Instruct、温度 0、每次至多 80 个新 token、三次重放。与穷举、单事件、时间窗、中心性等比较。后者试验中，图约束联合重放与穷举的家族精确匹配率均为 1，均值调用数 10 与 21。调用数是测量结果。人为注错、已知干净消息及候选事件可比性限制了推广。

这项工作已把**冻结失败、联合干预和子集穷举**联系起来。我们的差别应落在自然失败、无答案泄漏、按剂量随机化并积分掉成员选择上。不能用“首次枚举子集”或“找到一次成功的最小子集”立论。

### B · Lyu 等，2026　保留工件，清空对话

[When Are Parallel Subagents Effective for Coding? An Empirical Study on Repository Construction](https://arxiv.org/abs/2611.33893v1)  
Zhiheng Lyu、Chengyu Yin、Lingming Zhang。11-25，v1，预印本。[代码](https://github.com/cogito233/subagent-study/tree/a4c223c166c1afe19d7b24af7e56f8fec088fd7d)及[公开数据页](https://huggingface.co/datasets/cogito233/subagent-study-data)。核读第 2–5 节、表 1–6、图 5、附录检索及仓库说明。

NL2Repo 和 ProgramBench 各 30 个随机任务，另有困难任务分析。表 3 的 GPT-5.6 Sol 在 NL2Repo 中单体与同级子代理终分 67.7 和 70.6，平均标价成本 3.02 与 11.56 美元。对 3 个长任务、两代模型，执行 8–12 小时后从同一代码分叉，比较继续、连续新会话及另启多代理。六组中清空上下文的首小时均领先，终局清楚领先仅一组。按新会话链的成本截断，多代理早启动的优势减弱。此处代码仍在，多数早期收益不能单独归给人数组成。后续应分报首次成功与预算终点。

## 1.7　动态替换已经进入系统实现

### B · Liu 等，2026　运行时改变团队结构

[MAS-on-the-Fly: In-Context Structural Adaptation of LLM-Based Multi-Agent Systems](https://aclanthology.org/2026.emnlp-main.187/)  
Guangyi Liu、Haojun Lin、Huan Zeng、Heng Wang、Quanming Yao。[预印本](https://arxiv.org/abs/2602.13671v2) 02-14 首发，08-31 更新 v2。EMNLP 2026 主会。[代码](https://github.com/LARS-research/MASFly/tree/16b7b60919cef823c2abfcc2579a9f9037ba3821)。核读监督与替换机制、表 2–5、附录 B 和表 7–8、开销段落及仓库结构。

先检索经验并实例化工作流，再由 Watcher 纠正错误或移除并重新生成有严重问题的成员。Qwen3-235B-A22B-Thinking-2507，温度 0.6。测试集为 TravelPlanner 180、GAIA 110、HumanEval 158、MBPP 341、MBPP Pro 367。两阶段旅行规划中，最终通过率 39.4%，G-Memory 24.4%，AgentSquare 19.4%，另有 ReAct 等基线。相同底座，计入监督和实例化的阶段开销，部分任务多次运行。整体差异同时包含经验检索、结构、纠错与替换。若以自适应换人作为贡献，必须把监督器信息、替换数量和选择动作拆开。

### B · Lee 等，2026　按角色接替故障成员

[MA-Mesh: Resilient Multi-Agent Collaboration via Role-based Self-Healing](https://aclanthology.org/2026.emnlp-main.1443/)  
JunYong Lee、Woo Kyung Kim、Honguk Woo。[预印本](https://arxiv.org/abs/2611.06389v1) 11-04，所见 v1。EMNLP 2026 主会。检查角色故障转移、表 1、6、7、10 和附录 C、F 的相关部分。未确认作者的可用代码仓库。

代理监测响应与同伴反馈。出现超时或退化时，元代理用修订后的角色说明替补。GPT-4.1-mini-0414 主实验，Web 20 个任务、GUI 21 个任务，另含 GAIA 和 GPQA-Diamond。表 1 三次试验，GUI 的 Agent Chaos 列中 MA-Mesh 71.05，EvoMAC 48.01，MetaGPT 7.39。表 6 拆分代理与恢复模块成本。注入故障概率、实际替补人数和随机清空几席是三个不同变量。角色修订带来了新指导，不能直接外推到同一角色下的知识保留。

## 1.8　通信可能传播错误，也可能降低错误

### B · Gong 等，2026　消息与独立证据的交互

[When Upstream Messages Override Correct Answers: A Controlled Study of Multi-Agent LLM Collaboration](https://arxiv.org/abs/2609.36855v1)  
Yaxin Gong、Gangyi Zhang、Chongming Gao、Leyang Shen、Chenxiao Fan、Jiakai Wang、Dong Wang、Yang Liu、Wenjie Wang、Xiangnan He。09-29，v1，预印本。核读第 4–8 页、表 1、附录 A 的数据与干预说明。未确认代码仓库。

固定下游任务与证据，交叉有无独立证据、原消息、不提供消息与改写结论。五个接收模型，BIRD 150、L2W 120、LBM 160、HotpotQA 200、DROP 120 条。基线为无消息作答。论文报告特定条件下，错误消息可使至多 32% 原能答对的样本改错，审查的有害案例中 94% 采用上游具体错答。分母经过条件筛选，各任务的 SQL 执行、F1 和精确匹配不同。信息输入有变化，非等总 token 的更替试验。对本项目的提示是保留公开板的错误来源、何时再次可见，以及同一错误在分叉后第一次出现的位置。

### B · Chen 等，2026　交接实验本身也会出错

[What Survives Preregistered Testing in Multi-Agent Handoffs?](https://arxiv.org/abs/2612.04274v1)  
Xiaobo Chen、Genliang Zhu、Ziyuan Wang、Chu Wang。12-02，v1，预印本。核读第 1–4 页、各阶段试验对照、后段复现与输出截断检查，未逐表复核全部 34 张表。未确认独立仓库。

将带跨步骤约束的请求拆分并合并，改变子代理可见的原请求、交接结构和合并时重读，使用确定性评分和单上下文基线。作者报告七层冻结试验、9 个模型、8,000 余工作流。初始 Qwen3-8B 重读效应 +5.6 个百分点，经 Holm 调整 $p=0.028$，换题后 +2.4 点，$p=0.44$。成本和截断单列，单上下文在这些任务中始终最便宜。早期摘要为空、协调者越权代做都能制造差异。研究提醒我们先测“干预真正送达”和输出截断，再把指标解释为协作行为。题族内部变体不能当全新独立任务。

## 1.9　失败恢复与协作规模的竞争解释

### B · Yang 等，2026　保留动作还是重新开始

[EDGAR: Experience- and Graph-Guided Recovery for Agentic Reasoning](https://arxiv.org/abs/2612.05065v1)  
Ruiyi Yang、Du Yin、Lihuan Li、Hao Xue、Flora D. Salim。12-03，v1，预印本。核读方法、表 1、4–8、附录的评测与计时说明。未确认匹配的公开仓库。

用过往成功与失败轨迹驱动诊断，执行依赖图提出回退、保留或重启范围。六类基准七个评测集合，含 ALFWorld 274、WebShop 500、CronQuestions 1,000、GAIA 165、FRAMES、ToolMaze 的两个 400 项集合。与 ReAct、Reflexion、LATS、固定恢复范围及相同经验来源的变体比较。每回合按任务有不同的模型和工具调用上限，另报时间。表 1 的 Qwen3-8B 在七集合官方口径非加权均值为 49.6%，ReAct 37.2%。多数用三种子，GAIA、FRAMES 用一种子。改变的是轨迹恢复范围，含额外经验与诊断。若删掉某段失败历史就足够，换席位的组织解释会变弱。

### C · Kim 等　为什么要把并行搜索当作强基线

[Correlated Errors in Large Language Models](https://proceedings.mlr.press/v267/kim25e.html)  
Elliot Kim、Avi Garg、Kenny Peng、Nikhil Garg。[预印本](https://arxiv.org/abs/2506.07962v1) 2025-06-09，所见 v1。ICML 2025。[代码](https://github.com/nikhgarg/llm_correlated_errors_public/)。核对会议 PDF 的问题定义、过滤和结果，预印本版本记录。未复算其排行榜。

跨两个排行榜及简历筛选，涉及 350 余模型。作者考察两模型都错时是否给出相同错误答案，区分模型家族和提供方，并研究评委与筛选后果。某榜约六成的条件同错值得重视，它不等于所有问题的六成，也不等于同模型四次采样的错误相关系数。公开作答的观察比较没有统一推理预算。选择另一模型无法保证独立。团队设计应直接测同题四路的联合失败概率，并将共同困难与同伴传染分开。

## 1.10　更替率、知识保留与搜索的早期研究

### C · James G. March，1991

[Exploration and Exploitation in Organizational Learning](https://doi.org/10.1287/orsc.2.1.71)，*Organization Science* 2(1), 71–87，[原文](https://hiveresearchlab.org/wp-content/uploads/2013/12/march_1991_exploration_and_exploitation_in_organizational_learning.pdf)。以 1991 年期刊版为准，未核得更早版本日、修订日及原代码。重点核读相互学习、人员更替和环境变动，尤其原页 78–80、图 4。

组织代码从优于它的成员处学习，个人以 $p_1$ 吸收代码，每人每期以 $p_3$ 被替换为新知识向量。图 4 取 30 维、50 人、代码学习参数 0.5，80 次迭代，比较第 20 期知识量。快速社会化下中等更替可能改善代码，缓慢社会化下更替可降低知识。基准是不同社会化下的低或零更替，固定期数而无推理费用。**中间更优及其与共享速度的关系已有模型先例。** 持续随机流动与一次性固定 $k$ 的算子不同，代码准确度也不同于可验证成功率。

### C · Shengxiang Yang，2005

[Memory-Based Immigrants for Genetic Algorithms in Dynamic Environments](https://gpbib.cs.ucl.ac.uk/gecco2005/docs/p1115.pdf)，GECCO 2005，原页 1115 起。[机构条目](https://bura.brunel.ac.uk/handle/2438/5856)。未确认日级版本史与实验源码。检查第 2–5 页算法、表 1–2、结论。

基因算法每代注入随机个体，或由当前环境最适合的记忆个体变异出移民，比较无记忆、随机移民、传统记忆及组合。OneMax、NK(25,4) 与欺骗函数，种群 100，适用时记忆 10，移民比例固定 0.1，每设定 20 次同组随机种子，100 次环境变化。比较代际最优适应度。随机移民在非欺骗问题有益，在欺骗问题可能有害。论文中环境变化强度也用希腊字母表示，不能读成更替剂量扫描。若 LLM 工作者只各自采样、择优留存，清空部分工作者与这类多样性维护高度相邻。需要通过干预通信检验跨席作用。

## 1.11　“谁知道什么”与两个尚未读到全文的高风险近邻

### C · Jonathan Kush，2016 与 Argote、Aven、Kush，2018

[The Influence of Communication Networks and Turnover on Transactive Memory Systems and Team Performance](https://www.cmu.edu/sites/default/files/cmu-tepper-site-files/2025-06/2016-organizational-behavior-and-theory-kush-dissertation.pdf) 是 2016-04-05 署期的学位论文。核读第 3 章研究二的摘要、设计、操作和讨论，关联期刊论文 [The Effects of Communication Networks and Turnover on Transactive Memory and Group Performance](https://doi.org/10.1287/orsc.2017.1176) 只核出版页及摘要。后者作者为 Linda Argote、Brandy L. Aven、Jonathan Kush，*Organization Science* 29(2), 191–206。未核得完整版本史或代码。

研究二招募 503 人，组成 109 个四人组，练习后保持或替换一名成员，新人接受相同材料并继承网络位置。中心式和全连接式即时通信，考察编程及创意任务、交互记忆和表现。人类实验控制练习和任务过程。稳定时去中心化有优势，更替时中心结构可能促进新人整合。网络位置、专门知识和关系记忆都能改变表现。把社会心理构念迁移到模型之前，应先记录成员实际读过并再次使用的有效条目。

### A2 候选 · Atf 与 Lewis

[Evaluating Convention Resilience in LLM-Based Agentic Systems under Memory Disruption and Agent Turnover](https://conf.researchr.org/details/cascon-2026/cascontechnical-papers2026/1/Evaluating-Convention-Resilience-in-LLM-Based-Agentic-Systems-under-Memory-Disruption)，Zahra Atf、Peter Lewis，CASCON 2026，议程 11-12。**仅会议摘要和议程**。报告用 GPT-4.1 mini，规模 10、25、50、100，各 50 次，收敛的 182 个群体接受扰动。摘要明确提及按相同比例比较更替、全记忆删除和部分删除，以及规则驱动 Naming Game。其目标是惯例保持。剂量网格、身份实现与预算细节尚待全文，不能断称已隔离“人”的效应。

### B 候选 · 署名未核实

[Replace or Repair? Isolating Handover Value in Stalled Agents](https://openreview.net/forum?id=rBf29ZC7f7)，[可读的索引摘要与讨论](https://acceptodds.com/papers/iclr2027-35809)。索引显示为 ICLR 2027 投稿，未核实最终决定、版本史或代码。**原站要求浏览器验证，未取得正文**。摘要明示从同一停滞快照固定执行者与预算，交叉保留/重建上下文与有无建议。若全文属实，连“停滞点做反事实”也已有明确方法先例。此条进入风险清单，不用它推断未披露的团队数量、效应值或审稿结论。
