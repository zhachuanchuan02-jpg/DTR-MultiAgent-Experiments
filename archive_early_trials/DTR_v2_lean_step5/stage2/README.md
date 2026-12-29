# Stage 2 B+　Gate 2 复核入口

[研究报告](../STAGE2_REPORT.md)　·　[离线 Whom / When](../PRIOR_WHOM_WHEN.md)　·　[进度](PROGRESS.md)　·　[关闸记录](STAGE2_CLOSED)　·　[文件校验和](../STAGE2_SHA256SUMS)

**实验已封账并关闸。** 36 个独立题族，12 个重复块，384 个实跑后缀臂。无 Stage 3 授权。原有根目录 `PROGRESS.md` 在上次封存范围内，执行中逐批更新本目录同名文件，同时可从根目录 `STAGE2_PROGRESS.md` 访问。[停发与封账记录](docs/METER_AT_STOP.md)保留最终计费状态。

## 从图表回到原题

| 要核查的内容 | 可直接打开的资料 |
|---|---|
| 每题各臂是否解出 | [逐题矩阵](figures/family_browser.html) · [题族结果 CSV](analysis/family_outcomes.csv) |
| 各剂量及半清对两端的配对差 | [图 1 PDF](figures/01_dose_response.pdf) · [逐项区间](analysis/intervals.csv) · [统计 A](analysis/statistics_a.json) |
| 保留席、救回和反向丢失 | [图 2 PDF](figures/02_decomposition.pdf) · [逐题分解](analysis/decomposition.csv) · [无通信端点逐路径比较](analysis/path_check.csv) |
| 策略、错误、引理与跨席采纳 | [图 3 PDF](figures/03_mechanisms.pdf) · [席位](analysis/seats.csv) · [复用机会](analysis/reuse_opportunities.csv) · [依赖边](analysis/dependency_edges.csv) |
| 重采翻转与敏感性 | [图 4 PDF](figures/04_stability.pdf) · [逐臂翻转](analysis/resampling.csv) · [角色和掩码](analysis/exposures.csv) |
| 人员选择及触发规则 | [先验约定](docs/PRIOR_ANALYSIS_PLAN.md) · [决策明细](analysis/prior/decisions.csv) · [预测复算](analysis/prior/check.json) |
| 同一计费窗口的实扣与分摊 | [现金账](analysis/account.json) · [窗口](analysis/meter_windows.csv) · [各臂](analysis/cost_by_arm.csv) · [各调用](analysis/calls.csv) |

四幅图同时提供同名 PNG、SVG 和 PDF。[绘图检查](analysis/render_checks.json)记录图源和文件哈希。矩阵是无外部资源的离线 HTML。可展开题目，按救回、丢失、重采、翻转等条件过滤。[静态检查](analysis/matrix_check.json)核对 384 个结果格和 7 个筛选状态，未做浏览器实机目验。

`id` 或 `q` 为题号。`prefix` 是前缀。`on2` 表示开通分叉后的新同伴通信并清空两席，`off2` 关闭新增通信。其余后缀数字均表示清空席数。`ron2` 等以前导 `r` 标识重采块。没有重采的题在宽表里对应空格，不能按失败计。`slot` 为入组序号，`seat` 是物理席位，`role` 为当题固定的角色，`mask` 给出重置席位。`solved` 或 `y` 是相应层次的整题成败。`wins` 在运行表中统计成功提交次数，同一臂可有多次。区间表 `num/den` 按指标汇总，`valid` 为分母可用的重采次数，`degenerate` 标出经验分布退化。

**例**　F0025 从[前缀](logs/runs/F0025/prefix.json)进入[开通信半清](logs/runs/F0025/on2.json)与[关通信半清](logs/runs/F0025/off2.json)。通过题号、臂、轮次和席位可追到 `logs/calls/题号/臂/臂内轮次.席位.json`。后缀臂内 1–3 轮对应日志总轮次 4–6。按事件名查 [Lean 回执](analysis/Stage2Audit.json) 及[新卡引用](analysis/new_card_dependencies.csv)，区分整题成功、引用同伴引理、端点双败救回。

## 四层证据

1. **题源及输入。** [协议](PROTOCOL.md)、[108 题清单](data/pool_manifest.csv)、[前检回执](data/preflight.json)、[静态复查](analysis/static_second.json)、[不可变计划](data/plan.json)、[实际入组](data/selected.json)与[重放锁](data/replay_lock.json)。[提示审查](data/tip_review.json)和[命题分组](data/semantics.tsv)在后缀执行前完成。[重建结果](checks/FinalInputs.json)覆盖 5,448 个有效请求。`data/plan.sha256` 是 UTF-8 键排序紧凑 JSON 规范值的哈希。交付清单按原文件字节计算，包含末尾换行。
2. **执行及账单。** [双向对账](checks/FinalAccount.json)、[独立窗口复算](analysis/MeterRecheck.json)。[传输](docs/TRANSPORT_ADDENDUM.md)、[主机等待](docs/HOST_ADDENDUM.md)和[窗内分摊](docs/BILLING_ADDENDUM.md)分别说明异常处理。[未获有效响应的记录](logs/failures.jsonl)与[全批次记录](logs/batches.jsonl)独立保留。费用应以账户高水位为准，末次尾款未入账，逐调用费用含估计。
3. **Lean 复验。** [在线实现](src/verifier.py)、[独立源码重建](src/clean.py)、[成功索引](analysis/Stage2Audit.json)、[失败复查](checks/FinalNegative.json)。`audit_env/FinalPart01.lean` 至 `FinalPart03.lean` 对应三个新进程及 `logs/FinalPart*.log`。阶段检查点为 [前缀](checks/checkpoint_00.json)、[首题](checks/checkpoint_01.json)、[第 9 题](checks/checkpoint_09.json)、[第 18 题](checks/checkpoint_18.json)、[第 27 题](checks/checkpoint_27.json)、[第 36 题](checks/checkpoint_36.json)和[封账](checks/close.json)。
4. **独立统计。** [事件路径](src/events.py)与[首次块统计](src/paired.py)对照[洁净回执路径](tests/from_receipts.py)与[独立复算](tests/recompute.py)。[比对记录](analysis/DualStatistics.json)列出 651 个统计量和各层字段数量。[统计 B](analysis/statistics_b.json)保留第二套原始输出。第二路对失败诊断和可见性仍依赖原日志，语义分组共用。[相关研究](docs/COMPARATORS.md)区分原站、会议摘要和二手索引。

## 本机只读验收

在原工作区运行下列命令。它们不发起模型或计费请求，也不重新编译。第一步禁用 Python 套接字并模拟凭据函数，复查 [14 个关闭入口](analysis/ClosedEntryTests.json)、原封存文件、检查点、主要计数、首要检验、报告链接、图片和整包哈希。其中[报告数字复核](tests/report_numbers.py)还会从洁净回执重建 384 格结果，核对重采翻转、剂量和机制表、三个 VLR 分母、触发规则、权重与预测模型。第二步用系统工具逐文件复算 SHA-256。

```sh
cd "/Users/chen/cc随手做/DTR_v2_lean_step5/stage2"
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$PWD/src" ../.venv/bin/python -B tests/delivery.py
cd ..
/usr/bin/shasum -a 256 --quiet -c STAGE2_SHA256SUMS
```

保留目录结构。工作区使用 Python 3.11.18、NumPy 2.4.6、tiktoken 0.14.0 和 Matplotlib 3.11.2。两题源、分词缓存和两个 Lean 目录的 mathlib 以本地只读引用复用，Lean 版本为 4.33.1。历史核查需保留同级 `DTR_v1`、本项目既有 Gate 1 与 Gate 1.5 文件以及原虚拟环境。交付清单包括本目录正式文件与根目录两份报告、关闸标记及进度入口，排除生成缓存、临时目录和清单自身。抽离复制时应保留符号链接的依赖关系。
