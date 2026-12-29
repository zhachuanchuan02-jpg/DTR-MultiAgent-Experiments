# DTR Multi-Agent Experiments

这个仓库归档了我们在三个领域（Lean 4 数学证明、Python 修 Bug、本地多跳查资料）上关于多智能体交接机制的全部实验代码、题池、结果 JSON 和报告。

## 先看这 5 个核心目录

仓库里目录较多，主结论集中在这 5 个实验和总报告里，其余都是早期探索或过渡归档：

1. **总览交互报告**：[`reports/dtr_full_closure_plain_report.html`](reports/dtr_full_closure_plain_report.html)（下载后用浏览器直接打开，离线单文件）
2. **数学主线（DS 100 题）**：[`DTR_v7_fact_only_ds100_gold/`](DTR_v7_fact_only_ds100_gold)（完整 2×2，只发硬结论 23/100 最高）
3. **数学主线（Astra 100 题）**：[`DTR_v7_fact_only_astra_low_mathlib100/`](DTR_v7_fact_only_astra_low_mathlib100)（完整 2×2，只发硬结论 32/100 最高）
4. **数学骨架派单（30 题）**：[`DTR_v8_v2_pilot30/`](DTR_v8_v2_pilot30)（干净单洞 `sorry` 骨架 5/30，仍低于只发硬结论 6/30）
5. **写代码验证阶梯（24 题）**：[`DTR_code_verify_ladder/`](DTR_code_verify_ladder)（自写复现测试+补丁捆绑交接，23/24 份补丁照搬、救回 0/7）
6. **查资料 v2（100 题）**：[`DTR_deep_research_v2/`](DTR_deep_research_v2)（GPT 50 题 + DS 50 题，不换人 87.5% 照搬错答案，只看原文纠错 7/48 最高）

## 三领域核心对照

| 领域 | 验证器性质 | 题量 | 主要结果 |
| --- | --- | --- | --- |
| Lean 4 数学（v7） | 独立客观裁判（编译器内核） | 200 题（DS 100 + Astra 100） | 只发猜想 43/200（21.5%）最低；啥都不发 48/200（24.0%）；只发硬结论 55/200（27.5%），相对全空白 41/200 多 14 题（+7.0%，p = 0.024） |
| Lean 4 骨架派单（v8） | 含 `sorry` 半成品 | 30 题（Mathlib 长证明） | 68 次单洞派单，0 次补洞、0 题续写；`T8_v2` 5/30，低于 `T6` 6/30 |
| Python 修 Bug（第二轮） | 老手自写复现测试 | 24 题真实 PR | 自写测试让单人从 7/24 升至 17/24；补丁+测试捆绑交接时 24/24 对错与老手一致（23/24 份补丁逐字相同、救回 0/7），低于不传 19/24（救回 3/7，p = 0.625） |
| 查资料 Deep Research（v2） | 无客观裁判 | 100 题（GPT 50 + DS 50） | 错题 48 道上，不换人照搬 42/48（87.5%）、纠错 1/48；只看原文照搬 26/48（54.2%）、纠错 7/48，但误改对题 4 道；总分只看猜想 58/100、只看原文 55/100、不换人 52/100（未过 0.05） |

## 全部目录索引

### 1. 数学主线（Lean 4，重点看）

| 目录 | 内容 | 结果 / 归档说明 |
| --- | --- | --- |
| [`DTR_v7_fact_only_ds100_gold/`](DTR_v7_fact_only_ds100_gold) | v7 正式 DS 关思考，四科各 25 题，完整 2×2 | `T0 16` · `T5 17` · `T7 19` · `fact_off 21` · `T6 23`（提交 `6f932585`） |
| [`DTR_v7_fact_only_astra_low_mathlib100/`](DTR_v7_fact_only_astra_low_mathlib100) | v7 正式 Astra 6.3 low，Mathlib 长证明四科各 25 题，完整 2×2 | `T7 24` · `T0 25` · `fact_off 27` · `T5 28` · `T6 32`（提交 `847d4eeb`） |
| [`DTR_v8_v2_pilot30/`](DTR_v8_v2_pilot30) | v8 干净单洞 `sorry` 骨架派单，30 道 Mathlib 长证明 | `T0 2` · `fact_off 2` · `T5 4` · `T7 4` · `T8_v2 5` · `T6 6`（提交 `ac6b8e7f`） |

### 2. 写代码修 Bug（真实开源 Python PR）

| 目录 | 内容 | 结果 / 归档说明 |
| --- | --- | --- |
| [`DTR_code_2x2_pilot/`](DTR_code_2x2_pilot) | 第一轮 24 题盲测（Click 11 / Jinja 8 / marshmallow 5） | `C_tip_only 5/24` · 老手 `7/24` · `C_fact_off 7/24` · `C_fact_only 8/24` · `C_both 8/24`（13 题老手空交，样本偏少，提交 `1d515c12`） |
| [`DTR_code_verify_ladder/`](DTR_code_verify_ladder) | 第二轮 24 题验证阶梯（先写复现测试再修） | 老手 `17/24` · 严验证 `17/24`（救回 0/7） · 松验证 `19/24`（救回 2/7） · 不传 `19/24`（救回 3/7，提交 `9bf1fa0`） |

### 3. 查资料（本地离线多跳 Deep Research）

| 目录 | 内容 | 结果 / 归档说明 |
| --- | --- | --- |
| [`DTR_deep_research_pilot30/`](DTR_deep_research_pilot30) | v1 30 题（554 篇混合库 + 追搜门控） | 检索盲区和超时导致 GPT 24/30 题六组全同，已改做 v2（提交 `33e928a`） |
| [`DTR_deep_research_v2/`](DTR_deep_research_v2) | v2 10 题冒烟 + 50 题正式（GPT + DS，每题独立 20 篇零泄漏） | GPT 有效交卷 300/300、DS 299/300；照搬率不换人 87.5% vs 只看原文 54.2%（提交 `57fcc11`） |

### 4. 早期探索、过渡跑与辅助目录（留档备查）

| 目录 | 阶段 | 说明 |
| --- | --- | --- |
| [`DTR_v1/`](DTR_v1) | v1 | 最早的设计与原型代码 |
| [`DTR_v2_lean_step5/`](DTR_v2_lean_step5) | v2 | `step-5` 接入 Lean 的早期版本 |
| [`DTR_v3_golden/`](DTR_v3_golden) | v3 | `step-5 low` 150 题 + 动态换人（换一半人未赢，p = 0.932） |
| [`DTR_v4_astra63_low/`](DTR_v4_astra63_low) | v4 | `Astra 6.3 low` 72 题（换一半人未赢，p = 0.773；交流 +4.17%） |
| [`DTR_v5_ds_v41_flash/`](DTR_v5_ds_v41_flash) | v5 | `DS 关思考` 72 题（换一半人未赢，p = 0.867；交流 +5.28%） |
| [`DTR_v6_transplant_ds_pilot20/`](DTR_v6_transplant_ds_pilot20) | v6 | DS 20 题小试（`T0 4` · `T1 2` · `T2 2` · `T3 1` · `T4 3`） |
| [`DTR_v6_transplant_ds_main50/`](DTR_v6_transplant_ds_main50) | v6 | DS 50 题（`T6 11/50` 最高） |
| [`DTR_v6_transplant_ds_thinking50/`](DTR_v6_transplant_ds_thinking50) | v6 | DS 开思考 50 题（45/50 题前两轮未产出引理/思路） |
| [`DTR_v6_transplant_astra63_low/`](DTR_v6_transplant_astra63_low) | v6 | Astra 50 题（`T6 15/50`，相对空白 +10%） |
| [`DTR_v7_fact_only_ds100/`](DTR_v7_fact_only_ds100) | v7 过渡 | DS 早期 100 题（偏 FormalMATH，全挤在 13%～16%） |
| [`DTR_v7_fact_only_astra100/`](DTR_v7_fact_only_astra100) | v7 过渡 | Astra 16 题小池过渡跑 |
| [`DTR_v8_high_probe10/`](DTR_v8_high_probe10) | v8 探测 | 10 题高档位探测脚本与结果 |
| [`DTR_v9_interactive_lean10/`](DTR_v9_interactive_lean10) | v9 探测 | 10 题交互式 Lean/Mathlib 检索探测 |
| [`reports/`](reports) | 报告 | 离线单文件 HTML 报告汇总 |

## 脱敏说明

仓库已排除凭证文件（`.env`、`auth.json` 等）、虚拟环境、Lean `.lake/` 缓存、代码测试用克隆仓库和原始数据集文件。所有 Lean 4 通过判定均经洁净 Lean 4.33.1 内核核验，不含 `sorry` / `admit`。
