# DTR v3 主实验｜方案 B 最终验收说明

SCOPE: 150/150 primary + 15/18 complete repeats (Option B user-approved unblinding)

**2026 年 12 月 16 日，北京时间。用户批准按上述范围解除盲审并发布。派发保持停止。**

|验收项|采用范围|
|---|---|
|主结论|完整首跑 150 题 × 10 臂 × 12 席次，1,500 臂、18,000 席次。每档 N = 150|
|重复稳定性|完整 15/18 块，每档 15 对，合计 150 对，翻转 22 对。重复不扩充主分母|
|排除|M147、M217、M293 三题的首跑均保留。重复块分别保存 5、2、1 臂，三块全部退出稳定性分析，停止补采|
|审计范围|现存结果 400 项、历史复算及知识 2,541 项、资源 128,750 项均无分歧。历史逐席资源仅覆盖 13 个完整重复块。引用既有 11,679 项正例重编和 4,232 个可逐字核对的失败动作|
|事故边界|约 17 时 28 分至 17 时 32 分本地账本等文件从原路径消失，原因未明。保留 22,472 席成轮证据。末段回执未完整恢复，余额取历史最后稳定读数 4,011.0412 元|
|本轮|StepThesis 调用 0 次，Lean 进程 0 个，未访问独立留出题。Stage 3 仍待新授权|

[DISPATCH_STOPPED](DISPATCH_STOPPED) 字节不变。沿用[停发测试](recovery_22482/StopTest.json)记录的 67,416 项离线拒绝检查。旧数据库关闭状态无法核实。没有生成 MAIN_STEP5_CLOSED 或 inference_complete.json。本说明只签发限定范围的结果，不代表原计划 18/18 全部完成。

[正式主报告](../MAIN_STEP5_REPORT.md) · [Stage 3 冻结计划](../STAGE3_PRIOR_PLAN.md) · [审计历史](RECOVERY_STATUS.md) · [400 项重算](option_b/tables/paired_400.json) · [统计汇总](option_b/results.json)

## 保存与清理

原 [8,433 项索引](recovery_22482/SHA256SUMS) 保留不变，旧报告两份原件的逐字副本在 [previous](option_b/previous/)。[迁址核验索引](option_b/PRIOR_RELOCATED.sha256) 仅将这两个相对路径改指副本，所有摘要均与原索引一致。旧报告与恢复期记录中的盲态、断点和暂不发布结论仅反映当时情况。

[清理记录](option_b/cleanup.json) 保存清理前后空间与五个校验文件的哈希。确认无打开句柄、缓存内无符号链接或多链接文件，将原启动目录移回本项目 lean_env 后，仅移除本项目 runtime_mount 临时目录。恢复压缩包和审计数据保留。清理后未启动 Lean，未来复编需重新准备独立依赖环境。

在 main_step5 下可离线执行以下只读核验。第二条验证此次发布文件与恢复压缩包。

```sh
shasum -a 256 -c option_b/PRIOR_RELOCATED.sha256
shasum -a 256 -c option_b/SHA256SUMS
```
