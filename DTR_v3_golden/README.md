# DTR v3 · 第一步离线审题版

**当前状态为等待审题。实际 API 支出 0 元，未发起 step-5 请求。** 本地版本收录 416 道题，使用 FormalMATH-All 及 miniF2F Valid。Lean Workbook 与 miniF2F Test 尚缺可用的离线副本。全部参考证明均为本地另行撰写并通过 Lean 核验的版本。

## 看题与作决定

- 先看 [中文审题预览](CURATED_POOL_PREVIEW.md)。16 道样题逐题列出题意、Lean 目标、来源和本地证明行数。
- [完整清单](pool/manifest.csv) 及 [分区锁](pool/lock.json) 固定 16 / 320 / 80 道题的归属和顺序。[题源与版本](data/SOURCES.md) 说明了原片段如何定位。
- [预算与并发设计](design/CONCURRENCY_AND_BUDGET.md) 包括三档常规预算、全池扩跑、每个题号都有经费的压力场景和四席同步规则。[预算表](design/budget.csv) 和 [历史重采样](design/cost_and_time.json) 可直接复算。
- [核验说明](audit/REVIEW.md) 及 [汇总](audit/summary.json) 区分历史排重、声明编译、完整证明和模型实测。所有证明仅用于本地验证。费用与并发测试只使用合成数据以及 v2 的历史计费和延时表。

## 复核

在本项目根目录执行。前两条不需要重新编译题库。第三条使用固定路径的 Lean 4.33.1 和已有 Mathlib 缓存，冷启动需要时间。

```sh
shasum -a 256 -c SHA256SUMS
python3 -B scripts/check_release.py
python3 -B scripts/recheck_lean.py
```

第一条逐文件核对 [SHA-256 索引](SHA256SUMS)。第二条从相邻 v2 原件核对出处和历史清单，检查所有分区、纯题面、证明及两路静态凭据，再独立复算预算与模拟。第三条直接从交付版题面和本地证明复编，详见 [Lean 校验器说明](lean_env/README.md)。三条均可在没有服务密钥的情况下使用。

## 文件边界

| 目录 | 内容及使用范围 |
|---|---|
| [pool](pool/) | 人审元数据和锁定顺序，position 为分区内从 1 起的行号，domain_rank 为该领域内顺序 |
| [solver](solver/) | 仅含 opens、binders、goal 的独立文件。未来经批准只能提供对应阶段的一份文件。试水仅限 [probe10.jsonl](solver/probe10.jsonl) |
| [offline](offline/README.md) | 本地核验证明和工作底稿。不得用作求解上下文 |
| [lean_env](lean_env/README.md) | 只读复用库缓存的 Lean 校验器和夹具 |
| [audit](audit/REVIEW.md) 与 [logs](logs/) | 逐题来源、排重、验证证据和离线测试记录 |
| [design](design/CONCURRENCY_AND_BUDGET.md) | 预先确定的位置、重复块、预算和同步账本原型，无发送接口 |
| [scripts](scripts/) | 构建与复核脚本。日常核对使用上面的只读验收入口 |

SHA-256 覆盖正式报告、清单、纯题面、逐项证据、正式验证证明、构建脚本、预算、设计和正式日志。索引不自我引用。offline 下的原始草稿、试跑缓存、预检分区及工作交接记录均不参与正式交付的判定。项目原有隐藏目录不在索引范围内。不得将整个项目作为模型上下文上传。
