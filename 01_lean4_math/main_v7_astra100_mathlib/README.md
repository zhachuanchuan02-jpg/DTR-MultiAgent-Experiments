# Lean 4 数学主线：Astra 6.3 low（Mathlib 长证明 100 题，完整 2×2）

本目录是 Lean 4.33.1 下 4 席位团队交接实验的 Astra 6.3 low 正式 100 题（Mathlib 长证明四科各 25 题）。

结果：只发猜想 `T7` 24/100（低于全空白 25/100）、全空白 `T0` 25/100、单向断联 `fact_off` 27/100、两样全发 `T5` 28/100、只发硬结论 `T6` 32/100。

## 主要文件

| 文件 / 目录 | 用途 |
| --- | --- |
| [`run/report_2x2.md`](run/report_2x2.md) | 完整 2×2 最终报告（含新补跑 `T7`） |
| [`run/report.md`](run/report.md) | 初版单向 4 组报告 |
| [`run/metrics.json`](run/metrics.json) | 汇总指标数据 |
| [`run/cohort.json`](run/cohort.json) | 最终入选的 100 题清单 |
| [`pilot.py`](pilot.py) | 5 组实验状态流转与卡片拼接逻辑 |
| [`protocol.py`](protocol.py) | 提示词与输出格式约定 |
| [`verifier.py`](verifier.py) | Lean 4.33.1 编译核验与硬结论引用检查 |
| [`selection.py`](selection.py) | 题池筛选与四科均衡逻辑 |
| [`transport.py`](transport.py) | 模型调用封装 |
| [`quota_refresh.py`](quota_refresh.py) | 运行期间额度窗口检查 |
| [`pool/`](pool) | 冻结的 100 题输入 |
| [`t7_backfill/`](t7_backfill) | 补跑 `T7`（只发猜想）的脚本与结果 |
| [`test_offline.py`](test_offline.py) | 离线单元测试 |
