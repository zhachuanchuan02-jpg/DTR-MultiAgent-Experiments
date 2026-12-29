# Lean 4 v8：单洞 `sorry` 骨架派单（30 道 Mathlib 长证明）

测试把老手搭好、仅留 1 个空洞（`sorry`）且通过类型检查的证明骨架交给队友续写，是否优于只发零 `sorry` 硬结论。

结果：`T0` 2/30、`fact_off` 2/30、`T5` 4/30、`T7` 4/30、`T8_v2` 5/30、`T6` 6/30。68 次合法单洞派单里，0 次成功补洞、0 题续写成功。

## 主要文件

| 文件 / 目录 | 用途 |
| --- | --- |
| [`run/report_v8_v2.md`](run/report_v8_v2.md) | 30 题最终结果报告 |
| [`pilot30_cohort.json`](pilot30_cohort.json) | 盲抽的 30 道 Mathlib 长证明题单 |
| [`baseline_v7_pilot30.json`](baseline_v7_pilot30.json) | 同 30 题在 v7 里的对照成绩 |
| [`run_t8_v2_pilot.py`](run_t8_v2_pilot.py) | 实验主运行脚本 |
| [`pilot_v8_v2.py`](pilot_v8_v2.py) | 骨架过滤、单洞派单与补洞检查逻辑 |
| [`prepare_pilot.py`](prepare_pilot.py) | 准备题单与基线快照 |
| [`report_v8_v2.py`](report_v8_v2.py) | 生成结果报告 |
| [`quota_v8_v2.py`](quota_v8_v2.py) | 额度窗口检查 |
| [`test_t8_v2_offline.py`](test_t8_v2_offline.py) | 离线单元测试 |
