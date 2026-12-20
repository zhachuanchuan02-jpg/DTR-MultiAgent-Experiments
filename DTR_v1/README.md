# 多智能体推理团队的私有记忆重置

**v1.0　2026 年 12 月 14 日　REVISE**

先看一项可证伪的问题。四席团队在同一轮次尚未解决任务，随机清空几席的私有记录，能否在固定配额下同时胜过全留和全清？若有优势，断开后续通信还能否复制？其余席位有没有改变？

本次交付包括文献查重、公开档案复算、数学推导、前瞻性方案和设计代码。没有运行模型解题、部署验证器、购买资源或对外注册。数据中的公开实验来自原作者，规划表中的数值取自假设或数学运算。预审由同一会话分项完成。

## 阅读路径

| 要找的内容 | 入口 |
|---|---|
| 合订报告 | [可检索 PDF](output/pdf/DTR_研究报告_v1.0.pdf) 或 [单文件交互版](output/report.html) |
| 逐项对比、文献版本、AMS 题目和预算计算 | [本地筛选页](output/evidence.html) |
| 可编辑公式及文稿 | [合并 Markdown](output/report.md) 和 [分章清单](src/order.json) |
| 预注册草案 | [独立两页 PDF](output/pdf/DTR_预注册草案_v1.0.pdf)、[Markdown](src/06_prereg.md)、[待填配置](design/register.template.json) |
| 优先复核 | [重合矩阵](evidence/overlap_matrix.csv)、[23 题](evidence/ams_23.csv)、[全部 86 次候选理由](evidence/ams_answer_review.csv) |
| 实施和标注 | [固定提示](design/prompts.md)、[数据字典](design/codebook.md)、[回答约束](design/response.schema.json)、[事件约束](design/event.schema.json) |
| 统计与资源 | [功效](checks/numeric/power.csv)、[费用](checks/numeric/costs.csv)、[数学算例](checks/numeric/theory_examples.csv) |
| 复核范围与未决条件 | [预审记录](checks/referee/v1/report.md) |

两份 HTML 均可单独保存，打开后无需联网即可计算与筛选。PDF 内目录和页眉可以跳转。外部原文链接需联网。移动设备上的宽表可横向滚动。CSV 为 UTF-8，读取时请把月份和席位位串当成文本。

阅读报告时，建议先看第 2 页。第 4–24 页为综述，AMS 核查在第 15–19 页。第 25–27 页回答查重问题，第 28–37 页为提案，第 38–59 页为实验协议，第 60–64 页为资源与预审，第 65–66 页为登记底稿。第 31 页给出无协作的严格内峰反例，第 36–37 页说明端点界和逐席诊断。

## 证据范围

- [来源表](evidence/sources.csv) 有 72 条版本或入口记录，61 条带所取 PDF 的散列。包括同一工作的不同版本、不同入口和会议稿。按 reading_scope 判断阅读深度。两项重要近邻仍仅有摘要或二级索引，须保留其重合风险。
- [查询日志](evidence/search_log.csv) 有 133 次网页检索及 5 次未完成的认证请求。130 次网页检索解析出 [2,027 条链接](evidence/search_hits.csv)，其中 1,689 个不同链接。含重查与方法、费用、数据核对。另存 [arXiv 候选池](evidence/arxiv_screen.csv) 455 行，按基号为 450 条。它们都不代表精读论文数。[访问状态](evidence/index_access.csv) 说明了部分检索端的限制。
- [仓库清单](evidence/repositories.csv) 记录版本与检查范围。[近邻复算](evidence/neighbors.json) 只读取已有结果。论文或代码的许可由其原发布方说明。包内不再分发论文全文、题文、模型权重、他人工作区、作答对话或隐藏测试。
- AMS 使用完整的开工名册。见 [输入散列](evidence/ams_inputs.sha256)、[档案清点](evidence/ams_inventory.json)、[重建比对](evidence/ams_rebuild_digests.csv)、[名册外标签](evidence/ams_outside_roster.csv) 及 [统计摘要](evidence/ams_summary.json)。候选等价按题库答案核对，已见原标签，结论不包含原证明认证。9 月 p41 有续跑，不能凭队号合并记录。
- [数据文件版本](evidence/dataset_files.csv) 给出固定的下载入口与散列。[正式候选表](evidence/formal_frame.csv) 和 [先导候选表](design/candidate_frame.csv) 全部为 UNSCREENED。静态重复指纹和语法标记只供人工分流。尚无已通过题义、污染、合法性、可执行性或实际难度审查的研究样本。

## 只做本地检查

以下命令从解压后的 DTR_v1 根目录运行。Python 3.12，依赖记录在 [requirements.txt](checks/requirements.txt)。运行检查不需要模型、密钥或联网。安装依赖与取得外部原始文件另计。不要使用优化模式关闭断言。示例使用新的临时输出目录。

~~~sh
python -m venv .venv
. .venv/bin/activate
python -m pip install -r checks/requirements.txt
work="$(mktemp -d)"
python -B checks/verify_bundle.py
python -B checks/test_design.py
python -B checks/test_allocation.py
python -B checks/planning.py "$work/numeric"
python -B design/replan.py --discordance .30 --delta .08 --screen-cap 1200
python -B design/make_plan.py --snapshot EXAMPLE-ONLY --phase P1 --out "$work/plan.json"
~~~

自检只用合成夹具。规划脚本用有理数枚举和二项分布求和，不估计模型真实表现。[运行记录](checks/numeric/manifest.json) 包含主要数值脚本、输入与结果的校验信息。正式结论仍取决于报告第 3 部分的证明假设和第 4 部分的抽样条件。先导多块的题级均值只作描述，功效规划另取第一块预抽的锚点。

## 从外部来源复算

以下环境变量分别指向本地原作者仓库和固定版本数据。每个仓库的提交号见仓库清单。运行 AMS 时请保留 Git 工作树及版本记录。REF 目录下将两份 MathArena 数据分别命名为 09.parquet、10.parquet，FormalMATH 文件名为 FormalMATH_all.json。所有输入按数据清单取对应版本。

~~~sh
python -B checks/inventory_ams.py "$AMS" "$work/ams_inventory.json"
python -B checks/audit_ams.py "$AMS" "$work/ams" --reference-dir "$REF"
python -B checks/ams_review.py "$AMS" "$work/ams" "$REF" "$work/ams_answer_review.csv"
python -B checks/audit_neighbors.py "$STICKY" "$RAFFI/llm-collusion-replacement.zip" "$work/neighbors.json"
python -B design/make_plan.py --valid "$MINIF2F/MiniF2F/Valid.lean" --out "$work/candidate_frame.csv"
python -B checks/screen_formal.py "$REF/FormalMATH_all.json" "$work/formal"
~~~

AMS 指向 agent-sciences/agent-management-science-results。STICKY 指向 JvThunder/sticky-collusion。RAFFI 指向 Caracal51/llm-collusion-replacement。MINIF2F 指向 google-deepmind/miniF2F。未备两期题库时可省略 audit_ams.py 的 --reference-dir 选项，此时只复算仓库口径。ams_review.py 将已记录的逐项人工判断与固定输入对应，检查区间及代数恒等式。它不具备自动判断任意新候选等价性的能力。

## 将来如何实施

研究开始前先填配置、审定题族、实现隔离的后端和校验器、实测费用，并通过正负夹具。没有执行这些步骤时，不应把设计脚本当成完整推理平台。后续动作按报告第 4 部分锁定。这里只给接口，不含远程推理入口。

1. 工程检查用 make_plan.py。--phase tiny 在每个合格前缀跑 8 条后缀。若扩为 --phase P0，按同快照、同作业 id、同参数与种子核对已有 8 条后补缺，不以新队列位置重复运行。共有 25 条后缀。示例中的 P1 或 P2 默认固定哈希，仅用于调试。
2. 先导和正式格先冻结前缀合格名单。frozen.csv 与 eligible.txt 的格式在数据字典末尾。明确是否要用 --full-off 实跑无通信组。只生成一次实际分配表，保留外部存证。export 从已保存的分配重建同一作业清单。不能在看结果后换分配。
3. 结果对账后运行分析。只有预先指定的主域、合格的题族设计和完整审查才允许确认性解释。技术缺失仍保留预定行，用 missing_bounds.py 另作 P2 主效应界限分析。手工标注、事件级进度和费用曲线、混合效应敏感性需由实际研究实现，未假装有原始观测。

~~~sh
python -B design/allocate.py draw frozen.csv allocation.json --phase P1
python -B design/allocate.py export allocation.json jobs.jsonl
python -B design/analyse.py outcomes.csv eligible.txt pilot.json --phase P1 --allocation allocation.json
python -B design/replan.py pilot.json
~~~

P2 在新的独立目录重复冻结和分配，用 P2 代替 P1，另存正式结果。若选用 --full-off，分配、分析、缺失界限和预算四处须一致。缺失脚本接受 outcomes.csv、eligible.txt、allocation.json 和目标 JSON 路径。它只对 H3 给出最不利与最有利界，不修复次级结局。

## 重排文稿

源文件与页面生成器彼此分离，修改源稿后重新生成。已交付的 PDF 与 HTML 可直接打开，不需安装下列工具。排版环境使用 Node 24、KaTeX、markdown-it、Playwright 1.66、PyMuPDF 2.2、带中文字库的本地 Google Chrome。其他系统可通过 --chrome 参数提供浏览器可执行文件。字体与浏览器不同可能改变换行。页面数量或章节结构变更后要同步更新导出断言和目录页。

~~~sh
npm ci --prefix layout --ignore-scripts
python -m pip install playwright==1.66.0 pymupdf==2.2
python -B layout/export_pdf.py --qa "$work/pages"
python -B layout/build_index.py
python -B layout/check_index.py --qa "$work/index"
~~~

重新排版会改动输出文件及其 SHA-256。请在独立副本中操作。原发布包的 SHA256SUMS 用于核对交付时的字节内容。不要对重新排版的副本套用原校验表。

