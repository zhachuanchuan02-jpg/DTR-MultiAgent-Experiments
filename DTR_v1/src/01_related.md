## 1.17　六篇指定辅助文献　修复、预算与反例

### 定位、引导与路由

**C1**　[LLMs cannot find reasoning errors, but can correct them given the error location](https://arxiv.org/abs/2311.08516v3)，Gladys Tyen、Hassan Mansoor、Victor Cărbune、Peter Chen、Tony Mak。2023-11-14 至 2024-06-04，Findings of ACL 2024。[数据和标注](https://github.com/WHGTyen/BIG-Bench-Mistake)。核表 2、6 和回溯设置。四项 BIG-Bench 任务各 300 条轨迹，Dyck 986 条，另有 592 条的抽样口径，后两者不能相加。正确提供错误位置时，原错样本的修复多于随机位置，但原对样本也可能受损。错误定位是额外信息，现实停滞节点不能默认享有这一信息。

**B1**　[ProofCompass: Enhancing Specialized Provers with LLM Guidance](https://arxiv.org/abs/2507.14335v1)，Nicolas Wischermann、Claudio Mayrink Verdun、Gabriel Poesia、Francesco Noseda。2025-07-18，v1，ICML 2025 的第二届 AI for MATH Workshop。核方法、表 1 和尝试定义，未确认本法的公开复现仓库。通用模型给策略，从失败中选择引理，再由 DSP-v1.5 证明。miniF2F-test 的 32/128 次上限下为 52.5%/55.3%，单独 DSP 为 50.0%/51.6%。次数计专用证明器调用，不能把与 3,200 次的对比解释成等比例总成本节约。新方案应单列候选、反馈、验证和交接支出。

**B2**　[Optimizing the Cost-Quality Tradeoff of Agentic Theorem Provers in Lean](https://arxiv.org/abs/2606.04883v4)，Kári Rögnvaldsson、Chenhao Sun、Jasper Dekoninck、Martin Vechev。2026-06-03 至 11-26，v4，预印本。[代码](https://github.com/eth-sri/optimizing-lean-agents)。核第 6–9 页、实验筛选、仿真与消融。先用已解的 PutnamBench 子集 85 题，42/43 训练测试切分，基于失败估计再试的成功和费用，决定保留当前分解或重启。与固定步、定成本、重复错误门控等比较，作者报告相对固定步平均成本改善 28.2%。这是所选题集、路由器及预算曲线下的结果。改变人数之前应排除只需改变单路的重启时点。

## 1.18　固定前驱失败，比“再试一次”多获得了什么

**B3**　[BlueprintRepair: Typed Local Edits for Failed Lean Proof Blueprints](https://arxiv.org/abs/2607.28110v1)，Ruslan Khrulev。2026-07-30，v1，预印本。核表 1–4、第 5–7 页和附录协议，未核得独立代码存档。构造 142 个受控失败状态，普通状态上限 8 步、复合状态 12 步，匹配源码、诊断和输出上限，每个状态每接口一次。DeepSeek-V4-Flash 上类型化编辑、精确补丁、整文件重写最终分别为 104、109、104 题。10,000 个输出 token 时分别为 103、90、87 题。固定预算与最终排序可以翻转。合成故障有诊断优势，不能替代自然停滞。

**B4**　[Repair, Retry, and the Cost of Hindsight: Verifier Feedback in Formal Theorem Proving](https://arxiv.org/abs/2610.22698v1)，Jack Li、Sophia Li。2026-10-15，v1，作者标注 NeurIPS 2026 Workshop on AI for Verifiable Coding。[复现仓库](https://github.com/mathingleft/repair-retry-hindsight)。核正文表 1–2、第 4–5 页和附录的固定前驱、单样本与多次尝试口径。对 MiniF2F 中困难题，固定同一失败前驱，改变失败文本、诊断对应性、重试指令。单步实验按 pass@4，Qwen3.6-27B 仅重试 45/167，失败尝试加正确诊断 40/167。DeepSeek-Prover-V2-7B 对应 34/137 与 12/137。Qwen 上正确诊断相对只给旧代码有益，仍无优于独立重采样的明确证据。应保留“旧材料造成锚定”和“反馈有益”并存的可能。这是本项目最重要的数学近邻之一。

**B5**　[Fix, Not Just Resample: Bounded Compiler-Guided Repair in Lean 4](https://arxiv.org/abs/2610.26942v1)，Haotian Deng、Chris Farber、Sonal Narasimha、Samskrithi Sivakumar、Yexiang Xue。2026-10-18，v1，预印本。核表 1–3 和运行时分析。未确认作者仓库。共同完成的 1,990 道 LeanDojo 题，候选数 $K=1,3,5,8$，修复深度 $R=0,1,2,3$。$K=5$ 时从不修复到 3 次修复净增 82 题，均时从 116.0 升至 236.7 秒。还有 Lean Workbook 复核。局部 tactic 修复能以时间换覆盖。它与 B4 的整次重试具有不同干预尺度，两者不构成直接矛盾。

## 1.19　相邻检索结果如何改变问题

**组织行为。** [Li 与 van Knippenberg（2021）](https://doi.org/10.5465/annals.2019.0110) 在成员变动幅度中明确区分比例与成员中心性。[Trainer 等（2020）](https://doi.org/10.1177/1059601120910848) 讨论变动事件。[Carley（1992）](https://doi.org/10.1287/orsc.3.1.20) 研究人员流动中的组织学习。比例、时点、离开者的知识分布不能互换。[Choi 与 Thompson（2005）](https://doi.org/10.1016/j.obhdp.2005.06.003) 关联创意任务，[Call 等（2015）](https://doi.org/10.5465/amj.2013.0669) 把时间、离职者质量和补入者纳入单位表现。这几篇中除 Li 的综述外，使用出版记录和可见摘要定位。不能把人类离职率直接转成最优重置比例。

**负向证据。** [Park 与 Shaw（2013）](https://doi.org/10.1037/a0030723) 汇总 110 个独立相关，报告总体更替与绩效负相关约 −0.15，存在异质性。此处是关联。人类团队有关[间歇交互](https://doi.org/10.1073/pnas.1802407115)的研究提供另一种干预，在成员不变时调整交流时间。若这种干预同样有效，更替的必要性就值得怀疑。

**LLM 的集成与通信。** [Du 等](https://arxiv.org/abs/2305.14325) 的辩论、[More Agents Is All You Need](https://arxiv.org/abs/2402.05120v2) 的采样聚合、[Smit 等的 ICML 2024 对照](https://proceedings.mlr.press/v235/smit24a.html) 共同提示需要比较独立样本、调参和通信。进一步区分[逻辑谜题的逐步检验](https://arxiv.org/abs/2511.07784)、[置信度与多样性](https://arxiv.org/abs/2601.19921)、[冲突证据在多人交接中的丢失](https://arxiv.org/abs/2611.22245)及[网络拓扑与惯例](https://arxiv.org/abs/2610.31165)。这些工作为测量提供线索，不能合并成“多样性越高越好”的证据。

**规模与结构。** [Towards a Science of Scaling Agent Systems](https://arxiv.org/abs/2512.08296v3) 的 v3 报告 260 种配置、六个基准、五种架构与三类模型。应把成员数、通信架构与可用成本分开。[AgentDropout](https://aclanthology.org/2025.acl-long.1170/) 的删除改变活跃节点。[Recoverable Team Formation](https://ifaamas.org/Proceedings/aamas2018/pdfs/p1362.pdf) 的约束是成员失效后的技能覆盖。前者涉及计算节约，后者涉及技能冗余，都不能直接作为固定四席的剂量效应。

### 未处理成员的表现已有因果推断框架

[Hudgens 与 Halloran（2008）](https://doi.org/10.1198/016214508000000292) 第 3.3 节在本人不接受处理时，改变组内其他人的处理安排来定义间接效应。[Baird 等（2018）](https://doi.org/10.1162/rest_a_00716) 研究分组后先随机化处理比例、再分配组内成员的设计。这里核读其 2017 年工作稿第 2.2 节。两者提示必须保留一部分未处理成员来研究溢出。

第 3.7 节沿用这一解释。每席以相同概率被保留，因此对保留席取均值再按题平均，对应随机抽一席、使其不重置、在其余席均匀清空 $k$ 个的间接效应。本设计能克隆快照并在同一题上跑所有剂量，方差应按整题配对计算。不能把溢出效应概念本身作为本项目创新。

## 1.20　搜索等价、方法工具与可复核范围

**随机重启与种群搜索。** [Luby、Sinclair 与 Zuckerman（1993）](https://doi.org/10.1016/0020-0190(93)90029-9) 的问题是未知运行时分布下如何安排随机算法重启。[Evans 与 Majumdar（2011）](https://doi.org/10.1103/PhysRevLett.106.160601) 对扩散过程加重置研究首达时间。两者的时间参数与一次并行重置的人数不同。无通信且用任一成功计分时，本题精确退化为保留与重启的并行组合。多岛搜索也会交换信息。仅有通信图不构成超越种群搜索的证据。

**其他近邻。** [Yang（2008）](https://doi.org/10.1162/evco.2008.16.3.385) 将记忆或精英用于构造新个体。借用这个对照可比较空记录与仅保留通过验证的局部结果。[Depth as a Candidate Source](https://arxiv.org/abs/2611.12293v1) 则提示把不同预算深度当作获取互补候选的来源。[Turnover-Orthogonal Credit Assignment](https://arxiv.org/abs/2610.02847v1) 区分开放团队的人员变化与行动贡献，启发区分随机挑选与按贡献挑选。上述三条为摘要或方法线索。

**实现资源。** [Labtune](https://arxiv.org/abs/2611.03935v1) 和 [Teamknitt](https://arxiv.org/abs/2611.12545v1) 提供组织与信息共享的实验空间或工具设计。可利用其思路记录过程，不能据此预判哪一档更优。可将 [Semantic Context Handoff](https://arxiv.org/abs/2611.24357v1) 与 [Dynamic Context Allocation](https://aclanthology.org/2026.emnlp-main.1785/) 作为上下文压缩与取证路线补检起点。

### 如何复核检索

- 八组 arXiv API 主题查询共取回 455 条，按去版本基号为 450 条。含一个分页续取。对题名与摘要作规则初筛，跨学科及误命中均留在 CSV。这是检索池数，绝非精读数。
- 133 次网页查询中 130 次解析出记录，合计 2,027 行，含方法、基准与费用核对。另记录 5 次需认证的 Sider 查询。命中表保留标签、原链接及查询号。页面片段、镜像和重复结果可能并存，不能当成去重论文数。部分 API 的搜索反而漏掉已知 Gao 论文，精确题名、角色与笔记词组反查不可省。
- 核心文献以页表和干预说明为依据。其他条目在来源清单中按阅读范围标注。检得 PDF 只说明有文档可查。匿名稿、未收录论文、动态更新的项目页和未开放数据是主要盲区。

## 1.21　补检修正　组织知识传承已经有明确的替换模型

### A2 · Du 等，2026

[Relic: From Multi-Agent Collaboration to Persistent Organizational Capability](https://arxiv.org/abs/2609.32965v2)  
Hongyi Du、Tianyi Zhang、Weijia Zhang、Yi Yang、Haofei Yu、Kunlun Zhu、Tianxiang Dai、Shang Jiang、Zhelun Gao、Jiaxin Pei、Shang Zhu、Jiaxuan You。09-26 至 09-29，所核 v2 为预印本。查阅[作者页面](https://www.hongyidu.ai/relic/)、[代码](https://github.com/Hongyi-Du/Relic/tree/1d735bceb99349d1134776917a6f50dfa11bc4bf)及论文第 1–7 页、附录 B.4、C.2.2、G.2.1、G.6.1、I.1.2。该条从组织能力与人才流动词组反查补入。

**已明确的先例。** 第 20 页区分个人状态、共享工作和组织协议。更替会重建成员私有记忆、工作区、沙箱缓存、已读状态、承诺与局部经验，角色槽可保持。B.4 将部分和渐进更替列作后续问题。因此，连“提出研究部分人员更替”也不宜主张独创。

**实际实验。** 主研究为 10 项软件工作、3 个模型、360 次受控运行，对比个体、角色团队、结构化决策及加入可执行组织规则的系统。按 336 个调度步控制并另记 token。另一个研究对象是迁移到新目标时重新初始化八个席位，考察继承哪些组织协议。GPT-5.6 Terra 的 Text 与 Exec 各含 10 项工作、3 个种子，共新增 60 次，Fresh 复用 30 次。作者报告行为正确率分别为 Fresh 25.4%、Text 34.6%、Exec 41.2%。Exec 与 Text 比较的是规则能否执行。

**代码比对。** [较通用的模块](https://github.com/Hongyi-Du/Relic/blob/1d735bceb99349d1134776917a6f50dfa11bc4bf/environments/org_env/experiments/capability_transfer.py) 描述保留或更新整队的多种组合。[最终迁移文档](https://github.com/Hongyi-Du/Relic/blob/1d735bceb99349d1134776917a6f50dfa11bc4bf/docs/transfer.md)与运行入口只安排上述两种新目标处理。不能把模块中列出的选项当成论文已经跑完的比较。这里的区别是保持同一个未完成的任务和组织规则，改变私有状态的组合，并测量尚未重置者的响应。

