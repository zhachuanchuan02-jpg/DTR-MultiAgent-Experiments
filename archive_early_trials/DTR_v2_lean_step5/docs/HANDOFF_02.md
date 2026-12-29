# Gate 1 校准交接记录

2026 年 12 月 14 日北京时间约 03:26。阶段边界与第一份记录相同。前缀 14/14，168 次有效响应，F4601 第 2 轮第 3 席一次 503 后原载荷重试，实收数与总尝试数分列。11 题解出，3 题未解，故 12/14 的压力题条件未触发，两题另做独立无推理静态复核。仅 F3746、F3647、F2423 按顺序实跑 7 条 12 次的新路径。付费进程是 src/pilot.py inspect，日志在 logs/inspection.log。另有 src/rejudge.py prefix 的脱机重验，日志在 logs/rejudge_prefix.log。不要重发已启动的任务。

本轮独立题族为 14，预留 86 题没有发送。后缀总量为 252 次有效调用，累计应为 420。关闭门禁前核对 35 条完整运行记录和费用。关闭用 GATE1_CLOSED 文件，不能用校准执行器启动主试验。然后只用本地 src/rejudge.py suffix、src/boundary_audit.py、src/clean_audit.py、src/metrics.py、src/evidence.py、src/group_facts.py、src/settle.py、src/digest.py、tests/independent.py 复核。src/desk.py 只读取余额和总用量，不补发推理以刷新金额。所有费用对账从原始账单重算，避免混用中途统计。

当前运行中的明细在 logs 里为准。写门禁包时突出 3 个未解前缀上重复引理与公开内容的重合、输出截断、天花板与可能的后缀地板、主样本分层可得性、同输入实发漂移。根据已观察成本提出带重复块、安全余量、双通道与独立统计的 Stage 2 草案，提交讨论后就停。禁止进入 Stage 2 或 Whom / When。
