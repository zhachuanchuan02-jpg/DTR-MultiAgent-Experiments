# DTR Multi-Agent Experiments

这个仓库归档了我们在三个领域（Lean 4 数学证明、Python 修 Bug、本地多跳查资料）上关于多智能体交接机制的实验代码、题池、评分数据与报告。每个实验目录内都有 `README.md`，说明主要文件和对应结果。

## 先看这里

- 总览交互报告（下载后用浏览器直接打开）：[`reports/dtr_full_closure_plain_report.html`](reports/dtr_full_closure_plain_report.html)
- 全部代码与数据按领域整理为 5 个顶层目录：

```text
.
├── 01_lean4_math/              # 数学主线（Lean 4.33.1，200 题 2×2 + 30 题骨架派单）
│   ├── main_v7_ds100_gold/     # DeepSeek 关思考 100 题（结果：run/report_2x2.md）
│   ├── main_v7_astra100_mathlib/ # Astra 6.3 low 100 题（结果：run/report_2x2.md）
│   └── v8_skeleton_pilot30/    # 30 题单洞 sorry 骨架派单（结果：run/report_v8_v2.md）
├── 02_python_bugfix/           # 写代码修 Bug（24 道真实开源 Python PR）
│   ├── round1_2x2_pilot24/     # 第一轮 2×2 对照（结果：run/report_code_2x2.md）
│   └── round2_verify_ladder24/ # 第二轮验证阶梯（结果：run/report_ladder.md）
├── 03_deep_research/           # 查资料（本地离线多跳，零联网、零 LLM 裁判）
│   ├── v1_pilot30/             # 第一版 30 题（混合库，已升级）
│   └── v2_main50_gpt_ds/       # 第二版 50 题 × 2 模型 = 100 题（推荐看）
├── reports/                    # 离线单文件 HTML 交互报告
└── archive_early_trials/       # 13 个早期探索、过渡跑与探测目录
```

## 三领域核心结果

| 领域 | 验证器性质 | 题量 | 主要结果 | 目录 |
| --- | --- | --- | --- | --- |
| Lean 4 数学（v7） | 独立客观裁判（编译器内核） | 200 题（DS 100 + Astra 100） | 只发猜想 43/200（21.5%）最低；啥都不发 48/200（24.0%）；只发硬结论 55/200（27.5%），相对全空白 41/200 多 14 题（+7.0%，p = 0.0243） | [`01_lean4_math/`](01_lean4_math) |
| Lean 4 骨架派单（v8） | 含 `sorry` 半成品 | 30 题（Mathlib 长证明） | 68 次单洞派单，0 次补洞、0 题续写；`T8_v2` 5/30，低于 `T6` 6/30 | [`01_lean4_math/v8_skeleton_pilot30/`](01_lean4_math/v8_skeleton_pilot30) |
| Python 修 Bug（第二轮） | 老手自写复现测试 | 24 题真实 PR | 自写测试让单人从 7/24 升至 17/24；补丁+测试捆绑交接时 24/24 对错与老手一致（23/24 份补丁逐字相同、救回 0/7），低于不传 19/24（救回 3/7，p = 0.625） | [`02_python_bugfix/round2_verify_ladder24/`](02_python_bugfix/round2_verify_ladder24) |
| 查资料 Deep Research（v2） | 无客观裁判 | 100 题（GPT 50 + DS 50） | 错题 48 道上，不换人照搬 42/48（87.5%）、纠错 1/48；只看原文照搬 26/48（54.2%）、纠错 7/48，但误改对题 4 道；总分只看猜想 58/100、只看原文 55/100、不换人 52/100（未过 0.05） | [`03_deep_research/v2_main50_gpt_ds/`](03_deep_research/v2_main50_gpt_ds) |

## 脱敏与复现说明

- 仓库已排除凭证文件（`.env`、`auth.json`、`api.sh` 等）、虚拟环境、Lean `.lake/` 缓存、测试用克隆仓库和原始数据集文件。
- 所有 Lean 4 通过结果均经洁净 Lean 4.33.1 内核核验，不含 `sorry` / `admit`。
- 实验目录内的相对引用与 `manifest.json` 哈希保持原样，未改写任何实验代码或原始结果。
