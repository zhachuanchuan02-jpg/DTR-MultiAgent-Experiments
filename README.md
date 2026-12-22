# DTR Multi-Agent Experiments (v1–v6)

本私有仓库归档了“4 席位多智能体团队重组（重置私有状态 `k=0..4` × 通信开关 `on/off`）”在 Lean 4.33.1 形式化数学证明上的全部实验代码、测试脚本、题池、协议、修订锁与认证统计报告。

## 三模型正式实验全部收官

| 模型 | 目录 | 题量 | 主检验 (`on2 > on0 & on4`) | 通信平均净增益 (`on − off`) | 完整重考翻盘率 |
| --- | --- | --- | --- | --- | --- |
| `gpt-6.3-astra (low)` | `DTR_v4_astra63_low/` | 72 题 + 12 重考 | 未过 (`p = 0.7734`) | `+4.17 pp` (`[+0.14, +8.19]`) | `17/120 = 14.17%` |
| `deepseek-v4.1-flash` | `DTR_v5_ds_v41_flash/` | 72 题 + 12 重考 | 未过 (`p = 0.8666`) | **`+5.28 pp` (`[+2.22, +8.33]`)** | `15/120 = 12.50%` |
| `step-5 (low)` | `DTR_v3_golden/` | 150 题 + 15/18 重考 | 未过 (`p = 0.9320`) | `+0.80 pp` (`[-1.87, +3.47]`) | `22/150 = 14.67%` |

## 单席知识移植预实验（v6 Pilot20）

| 模型 | 目录 | 题量 | 五组胜题率（`T0_blank_on` / `T1_lemma_on` / `T2_idea_on` / `T3_fail_on` / `T4_all_off`） |
| --- | --- | --- | --- |
| `deepseek-v4.1-flash` | `DTR_v6_transplant_ds_pilot20/` | 20 题（筛 39 题入组，4 域各 5 题） | `4/20 (20%)` / `2/20 (10%)` / `2/20 (10%)` / `1/20 (5%)` / `3/20 (15%)` |

详见 `DTR_v6_transplant_ds_pilot20/dtr_v6_transplant_pilot_report.md`。20 题预实验未观察到静态交接笔记相对空白基线的正向增益；下一步将扩跑至 `n=50` 并补入 `T5_keep1_on` 正对照，同时在 `gpt-6.3-astra (low)` 上同步复现。

## 交互式报告

- `reports/dtr_three_models_comparison.html`：**三模型全大白话交互对比报告**（离线单文件，含 100% 实测数据与 SVG 交互图）
- `reports/dtr_v4_astra63_vs_v3_step5_comparison.html`：`astra6.3` vs `step-5` 双模型大白话对比报告

## 脱敏与排除说明

已自动排除任何私钥/凭证文件（`.env`、`auth.json`、`*api_key*` 等）、虚拟环境、Lean `.lake/` 编译缓存、海量逐席原始日志（`calls/`、`rounds/`）及超过 20 MB 的单文件。所有通过判定均经洁净 Lean 4.33.1 内核核验，不含 `sorry` / `admit`。
