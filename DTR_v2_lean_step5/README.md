# DTR v2 · Lean 4 × step-5

本目录限于 Gate 1。先读 [门禁讨论包](GATE1_BRIEF.md)、[进度](PROGRESS.md) 和 [逐题账单及指标](docs/GATE1_DATA.md)。只有先导分区进入过推理服务。封账后的 `GATE1_CLOSED` 会让在线调度入口在发送前退出。没有 Stage 2 或 Stage 3 的付费执行入口。

## 复核路线

| 问题 | 查看 |
|---|---|
| 文献证据等级 | [近邻复核](docs/NEIGHBORS.md) 与 [访问记录](docs/near_access.json) |
| 题目从哪里来、做过哪些改动 | [先导协议](docs/PILOT.md)、[变更顺序](docs/CHANGELOG.md)、[固定题单](data/pool_manifest.csv)、[来源复核](analysis/source_check.json) |
| 额度为何与单批差值不同 | [费用原始读数](logs/billing.jsonl)、[逐窗口归属](analysis/bill_windows.csv)、[逐次延迟与用量](analysis/calls.csv)、[汇总账单](analysis/account.json) |
| 验证器是否拒假 | [本机运行时](lean_env/FILES.md)、[正负夹具](logs/fixtures.json)、[修订版回归](logs/fixtures_exact.json) |
| 同一题如何分支 | [冻结数据](data/snapshots/)、[锁定配置](data/gate1_plan.json)、[消息与动作对照](analysis/controls.json)、[输入重建](analysis/inputs_audit.json) |
| 单轮配额检查如何隔离 | [计划及载荷哈希](data/cap_plan.json)、[逐席配对](analysis/cap_diffs.csv)、[单轮判定](logs/cap_judgments/) |
| 哪些证明算模型解出 | [命令行重验](analysis/Gate1Audit.json)、[模型原始回复](logs/calls/)、[冻结事件](logs/runs/)、[独立复算](analysis/second_counts.json) |
| 私有引理是否独有、同伴是否复述错误 | [私有与公开命题等价检查](analysis/overlap.json)、[公共板审计](analysis/public_channel.json)、[反例与时间顺序](docs/TIP_CASE.md) |
| 下一阶段如何复核 | [方法草案](docs/REVIEW_DESIGN.md)、[条件预算表](analysis/planning_only.csv) 与 [入组测算](analysis/enrollment.json) |

### 只读完整性核对

在本项目目录使用本地 Python 和 Lean 环境，无需服务器密钥，也无需模型请求。先检查封存数据。第二条命令只重算校验和。

```sh
test -f GATE1_CLOSED
shasum -a 256 -c SHA256SUMS
.venv/bin/python -B tests/check_delivery.py
```

第三条命令把手工排版的 14 道前缀、21 臂价格与结局、错误率、五组规划预算逐项对回数据文件，并核对本地链接和封存摘要。以上操作均为只读。

### 离线统计与洁净复核

下列脚本不调用推理服务，不刷新账单。会更新派生统计与重验时间戳。为保留封存校验和，建议在项目的工作副本上使用。Python 依赖版本见 [requirements.lock](requirements.lock)。Lean 编译版本见 [lean-toolchain](lean_env/lean-toolchain)。启动器使用同一用户的本机工具链与项目内预编译依赖。

```sh
bash tests/offline_review.sh counts
bash tests/offline_review.sh lean
```

第一条重建 3×4 步的历史消息、计费归属和所有合计。第二条另行启动 Lean，按记录的可见集合重做判定，普通命令行再独立编译全部计入 Step-5 的证明。每次核验都不复用 Lean 内存中其他作答的命名空间。原始台账、花费、请求哈希和快照为复核输入，不能用新的模型请求代替。

`lean_env/Gate1Audit.lean` 为全部获接受的实验提交，`Gate1Prefix.lean`、`Gate1Sample.lean` 是早期子集检查，统计时不重复添加。`Gate1SanityOnly.lean`、`Gate1TipControl.lean`、`Gate1Overlap.lean` 分别检验未解题的可证性、一个具体错误提示和私有命题重合。这三份由 Codex 另写的质控材料不计入实验。原始数据集、反例测试、被拒绝的模型稿中可能有占位证明，审计只允许通过真实 Lean 检查且公理合规的提交。

`logs/offline_transport.txt` 与 `logs/offline_cap_test.txt` 是断网单元测试记录，测试请求和金额只驻留在临时夹具中。实账的唯一原始来源是 `logs/billing.jsonl`。工程文件、数据、收发回执、分析、文档与图的摘要列在 `SHA256SUMS`。第三方依赖树和包缓存不在清单内。
