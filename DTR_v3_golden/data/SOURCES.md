# 题源和本地版本

本轮只读本机公开题源的副本。出处地址沿用 [v2 当时登记的版本](../../DTR_v2_lean_step5/GATE1_BRIEF.md)，本轮没有联网核对下载页面。以下索引结合快照文件的 SHA-256 和原定理名定位，网页题号可能与本地顺序不同。

| 来源 | 本地原件 | 定位方法 |
|---|---|---|
| [SphereLab/FormalMATH-All](https://huggingface.co/datasets/SphereLab/FormalMATH-All/tree/8eea2550f174ce8b95444334da18a7473c2d169c) | [FormalMATH_all.json](../../DTR_v2_lean_step5/data/FormalMATH_all.json) | F 加四位编号，从 0 开始编号，共 5,560 条。取对应行的 autoformalization。子集沿用 source 字段原拼写，含 olympid 等。 |
| [google-deepmind/miniF2F Valid](https://github.com/google-deepmind/miniF2F/blob/f0a20e14c1eeccd859d51bb4c2b3ee487889c303/MiniF2F/Valid.lean) | [Valid.lean](../../DTR_v2_lean_step5/data/Valid.lean) | M 加三位编号，与 v2 一致。跳过名称含 .variants. 的定理，按文件顺序从 1 起计，共 244 条。miniF2F 题面原文件署名 OpenAI 等，标有 Apache 2.0。 |
| [internlm/Lean-Workbook](https://huggingface.co/datasets/internlm/Lean-Workbook) | 未发现本地可核快照 | 本次收录 0 道。无可申报的原库证明。 |
| [google-deepmind/miniF2F Test](https://github.com/google-deepmind/miniF2F) | 未发现本地可核的 Test.lean | 本次收录 0 道。 |

原文件摘要分别为

- FormalMATH_all.json 　`4497c68a209c0591b58283257156876873ea800ab10649965c071c25100a22c9`
- Valid.lean 　`57fd247dd3539ce91e6c9659d00490c5b473b4d1aafae53f46455c92419b8850`

[逐题来源](../audit/provenance.jsonl) 保存原定理名、原始片段 SHA-256、编号、文件索引、题源链接、记号适配和输出声明摘要。FormalMATH 的原始片段为 autoformalization 字段全文，miniF2F 为原定理名后到证明分隔符前的签名片段，计算方式见 [inventory.py](../scripts/inventory.py)。仅将原题自然语言用于额外排重和人读题意核对，求解入口没有原文件、解答、编译反馈或题名。

统一使用本地 Mathlib 导入，保留题目所需 open 行。去掉 miniF2F 的 answer 包装，保留所需证明的数值目标。M040、M099 内联局部定义，F0019、F1336 为匿名假设命名。四处均经 [Iff.rfl 检验](../lean_env/PortAudit.lean)。少数旧版大算子记号从 in 改为 ∈，所有适配记录在逐题来源表中。语义主张以入库的 Lean 命题为准。证明通过不能替代对原竞赛自然语言和自动形式化逐词一致性的人工审查。

项目里的新题指未与 v2 清单和筛选记录重复。公开题可能已有别处的解答，无法由本轮去重推出模型训练史未见。将来补充缺少的题源时应在新版本中增量排重、逐题验证、重新编制锁定清单，保留本版记录。补源前不宜称本版已满足全部指定题源。
