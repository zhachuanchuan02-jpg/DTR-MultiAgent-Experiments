# DTR Multi-Agent Experiments (v1–v5)

本私有仓库归档了“4 席位多智能体团队重组（重置私有状态 `k=0..4` × 通信开关 `on/off`）”在 Lean 4.33.1 形式化数学证明上的全部实验代码、测试脚本、题池、协议、修订锁与认证统计报告。

## 目录结构

| 目录 / 文件 | 模型 / 内容说明 |
| --- | --- |
| `DTR_v1/` | 初代探索实验代码与脚本 |
| `DTR_v2_lean_step5/` | Lean 4 接入与 `step-5` 早期验证 |
| `DTR_v3_golden/` | **`step-5 (low)` 正式主实验**（320 筛 / 150 入组 + 15/18 完整重测）与 Stage 3（80 道留出题）报告与统计表 |
| `DTR_v4_astra63_low/` | **`gpt-6.3-astra (low)` 正式主实验**（158 筛 / 72 入组 + 12 组完整重测）全部代码、测试、修订锁链与认证审计报告 |
| `DTR_v5_ds_v41_flash/` | **`deepseek/deepseek-v4.1-flash-1214` 专属实验工程**（API 探活、Token 对齐校准、三梯度摸底探针及 Phase 2 150 题主实验脚本；**不含任何 API Key**） |
| `reports/dtr_v4_astra63_vs_v3_step5_comparison.html` | `astra6.3` vs `step-5` 全大白话交互式对比报告（离线单文件） |

## 脱敏与排除说明

为保障安全与仓库整洁，已自动排除：
- 任何私钥 / 凭证文件（`.env`、`auth.json`、`*api_key*` 等）；
- Python 虚拟环境、Lean `.lake/` 编译缓存及 `build/` 产物；
- 原始海量逐席日志（`calls/`、`rounds/`、`barriers/`、`intents/`、`*.sqlite*`）与大于 20 MB 的单个文件。

> 所有实验均经洁净 Lean 4.33.1 内核核验，不含 `sorry` / `admit`。
