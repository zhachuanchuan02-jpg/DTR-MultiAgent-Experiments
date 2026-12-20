<!-- DTR3 • checkpoint 22214 • not a gate -->
# DTR v3 运行断点

**因 StepThesis 拒绝推理暂停，尚未关闸。** 已完成 150 题主块，18 个完整重复块中完成 13 个。原始账本与本地核验目录保留，未生成最终放行标记。

- [阶段报告](../MAIN_STEP5_REPORT.md)、[进度](PROGRESS.md)、[权限与待补记录](checkpoint_22214/PROVIDER_PAUSE.md)、[控制候选稿](../STAGE3_PRIOR_PLAN.md)。
- [事前协议](PROTOCOL.md)、[锁定计划](data/plan.json)、[主块及重复顺序](data/selection.json)。
- [逐笔](analysis/calls.csv)、[逐臂](analysis/all_arms.csv)、[逐题](analysis/all_questions.csv)、[逐臂缺口](analysis/missing.csv)、[逐席恢复清单](analysis/missing_seats.csv)。账本的 id 对应逐笔表，p、arm、r、seat 指定唯一席位。充值和推理权限需分开核实。
- [输入复核](analysis/InputIsolation.json)、[账单复核](analysis/BillingAudit.json)、[内核复核](analysis/MainStep5Audit.json)、[双路统计](analysis/DualStatistics.json)、[临时停发拦截](checkpoint_22214/analysis/NetworkDenial.json)。

checkpoint_22214 是独立保存的中期审计。analysis 中的 all_arms 和 all_questions 包含所有实际开销，缺席不会补零当作结果。checkpoint_22214/analysis 中的 arms、rounds、questions 仅纳入 320 个前缀、150 个主块和 13 个完整重复块。实际原始回执有 94 条额外用量。初次主块与前缀的洁净进程记录在 audit/kernel，重复部分和补充证书在 checkpoint_22214/audit/kernel。其余中期统计与四组带标记的内部图仅供核对，最终评审保留到重复块全部完成。

核对文件可在本目录执行 `shasum -a 256 -c SHA256SUMS`。索引包括本阶段报告、锁定输入、付款与校验代码、实际计费和回执、全部轮次及中期证书。排除临时目录、缓存、锁、零字节 WAL、SQLite 临时共享内存、索引本身和历史库。主账本单文件已通过独立完整性检查。后续若恢复授权，应保留暂停时的原始证据版本。
