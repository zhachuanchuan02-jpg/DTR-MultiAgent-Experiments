# Gate 1.5 复核入口

本目录只包含本次八题信号探针。研究结论、费用和备选方案见[门禁简报](../GATE1_5_BRIEF.md)，按实际分支列出的结果见[测量明细](docs/MEASURED.md)。[终止文件](../GATE1_5_CLOSED)表明没有后续阶段的权限。请保留上一轮的关闸文件、[本轮方案](data/gate15_plan.json)和[命题分组锁](data/semantic_lock.json)。

## 只读核验

从项目根目录执行以下命令。不需要网络、计费账户或模型服务。上一轮的 916 项文件使用归档版进度还原首次交付时的哈希。第二条命令还检查申报题数、回复数、检查记录、独立核验、已计费范围、表格和本地链接。

```sh
.venv/bin/python -B gate15/tests/original_freeze.py
.venv/bin/python -B gate15/tests/bundle.py
.venv/bin/python -B gate15/tests/brief_numbers.py
shasum -a 256 -c GATE1_5_SHA256SUMS
```

已有本地工具链和预编译库时，可以直接重编下列独立证明文件。每条命令启动新进程。Mathlib 是固定本地依赖，模板中不包含实验席位以外的解答。手写见证仅供题源质量复核。

```sh
gate15/lean_env/runlean Gate15Audit.lean
gate15/lean_env/runlean Gate15Trace.lean
gate15/lean_env/runlean Gate15Semantics.lean
gate15/lean_env/runlean Gate15Simple.lean
gate15/lean_env/runlean SourceWitness.lean
gate15/lean_env/runlean PoolStatic.lean
```

## 复算顺序

下列流程读取本地副本，运行及分析脚本会重新生成时间戳或表格。请在保留相同项目层级及相对依赖关系的工作副本中复算，封存原件可用于校对。整个流程不会发送模型请求。费用复算只使用已记录的数值和调用计数，无需刷新余额。独立核验的可信根仍是固定版本 Lean 内核与 Mathlib。

```sh
set -eu
cd gate15
export PYTHONPATH="$PWD/src"
PY=../.venv/bin/python
export PYTHONDONTWRITEBYTECODE=1
"$PY" tests/sources.py
"$PY" tests/check_timing.py
"$PY" src/draft_check.py --final
"$PY" src/boundary_audit.py
"$PY" src/semantics.py check
"$PY" tests/semantic_links.py
"$PY" tests/private_tactics.py
"$PY" tests/easy_recheck.py
"$PY" src/clean_audit.py
"$PY" src/trace_check.py
"$PY" src/rejudge.py prefix
"$PY" src/rejudge.py suffix
"$PY" src/metrics.py
"$PY" src/evidence.py
"$PY" src/vlr.py --reviewed
"$PY" tests/independent_links.py
"$PY" tests/ledger.py
"$PY" src/settle.py
"$PY" tests/amounts.py
"$PY" tests/independent.py
"$PY" src/results.py
"$PY" src/knowledge_path.py
"$PY" src/role_scope.py
"$PY" tests/no_splice.py
"$PY" src/planning.py
"$PY" tests/recompute_plan.py
"$PY" tests/quantity_basis.py
"$PY" src/appendix.py
```

## 证据结构

- [原始协议](PROTOCOL.md)和[运行说明](docs/RUNBOOK.md)记录提示规则、题目独立性及预算条件。题源与令牌编码资源为上一轮固定版本的只读链接。
- [每次请求与回复](logs/calls/)和[批次顺序](logs/batches.jsonl)用于重建同步屏障、看板和可见依赖。[原始草稿](logs/prefix_drafts/)和[第三轮提示审核](data/tip_decisions.tsv)均保留。最终快照和内容哈希保存在[快照目录](data/snapshots/)。
- [原始判定](logs/runs/)按题目与实验臂分别保存。普通命令行重建通过项的完整依赖闭包，另由独立的证明项依赖检查与汇总程序交叉核对。每组命题的[语义判断](data/semantics.tsv)、[检查证书](analysis/semantic_lean.json)、[独立依赖复算](analysis/link_check.json)可以分别审阅。
- [账单](analysis/account.json)和[费用窗口](analysis/bill_windows.csv)区分账户实测、归属判断和迟记估计。当前阶段按账户高水位约束，任何估计都不能代替缺失的账单记录。
- [容量测算](analysis/planning.csv)仅按已有历史总量和本轮真实单价计算。未挑选、提交或开跑主实验题目。

历史存档中的相对链接按存档时的项目根目录解析。此处核验材料不构成把授权范围扩展到新题或主实验的指令。
