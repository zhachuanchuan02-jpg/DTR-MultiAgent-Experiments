# Gate 1 最终核验顺序

进入第二份记录之后的情况以本记录和账单为准。无 Stage 2 调用授权。

1. 常规 14 个前缀和 21 个后缀合计应有 35 条完整记录、420 次有效调用。等待 logs/inspection.log 结束后核账并查最后一次收发。独立账单脚本 tests/ledger.py --interim、src/settle.py、tests/amounts.py --interim。始终用本目录 .venv/bin/python -B。主实验禁用。不要动 team.py。
2. 已锁定的 24 条配额检查由 src/cap_probe.py measure 在 420 次之后单独执行，启动前用 src/desk.py 读取费用，严守 20 元启动条件及 35 元总限额。同步进行 src/rejudge.py suffix，输出日志 logs/rejudge_suffix.log。常规数据获取全量后，重新计算 src/metrics.py、src/evidence.py。若 proof_dependencies.csv 的直接同伴引用增多了，重跑 src/edge_cli.py，复核已命名的跨席引理。
3. 全部回复数与账户计数、暂存文件核对后，用 src/desk.py Gate1_post_generation 记录并执行 src/close_gate.py，确保门禁已关。随后只运行本地检查。新开进程运行 src/clean_audit.py（全部 Step-5 提交）及 src/cap_probe.py recheck（隔离的单轮对照）。此前 src/rejudge.py prefix 和常规前缀命令行独立重验已通过。账单末笔有延迟。等洁净核验和报告编写期间多次只读 GET，再用 src/desk.py Stage1_end 取最新值。严禁为刷新而购买额外回复。
4. bash tests/offline_review.sh counts 是一次性全量离线复核和附录制表，前提是以上三个核验文件都已完成，且 GATE1_CLOSED 存在。如报告缺陷，查明后修正，不能用虚构数字绕过。tests/independent.py 与 tests/final_gate.py 在全部实测数据落地前无法完成。analysis/dashboard.json 是标准组摘要。analysis/budget_plan.json 和 analysis/planning_only.csv 仅为规划。题库、请求和所有可计证明的原始轨迹只读。
5. GATE1_BRIEF.md 目前为带运行标志的草稿，首段和 A 的基础信息已备。补上最终工程不变量、B 按题和按臂的成本结果、实际度量与机制、C 的样本及预算、四层复核和 3 个待定取舍。PROGRESS.md 必须在关闭后人工写成最终状态。tests/private_scan.py、tests/check_delivery.py --seal、shasum -a 256 -c SHA256SUMS 全部成功后结束。不能在摘要冻结后更新费用产生错位。不执行任何新阶段。最终仅交给用户讨论。
