# Stage 2 运行记录 02

2026-12-13 23:58 UTC。18/36 入组，31 个完整前缀，372 个有效返回，已出现一次 503，单席重试且两路账单核对一致。已按 docs/HANDOFF_01.md 逐个核查到 F3643。data/review.tsv 每行依次是题号、座号、K 或 W、理由，制表符分隔。data/semantics.tsv 只需入组题的私有已核引理，每组为题号、英文简称、逗号分隔的私有别名、语义分类、证书名或短横、中文判据。public 含旧板直接或等价信息，earlier 是冻结板外且历史已露，private 表示两者均无，其他排除。命题对应文件 qa/sem_题号.fragment。src/knowledge.py view 显示首批未编码条目，后接具体题号时显示其完整信息。现有证书需全部重编。F0890、F5129、F0738、F0153 有同错复现候选反例，务必在报告中挑选有证据的案例，避免将先后顺序直接解释为因果。M202 的 indexed 组和 M044 的 bridge 组可做从严敏感性。

前缀运行中可用 tests/drafts_only.py 和 tests/amount_smoke.py 后接完整前缀数做只读跟踪。全量检查时避免并发启动多个 Lean。离线层 1、2、3 已在 tests/checkpoint.py 编排，先运行前缀检查 0，之后由冻结脚本自动触发 1、9、18、27、36。首批 15 个成功通过额外 SmokeRaw 跨目录 CLI 检查。tests/paired_fixture.py 已对 651 个指标独立算术核对无分歧，仅在内存产生测试数据。正式实跑在封账后才读各臂结果。

后缀启动后仍需持续跟踪预算、进度、失败与阶段信号。运行顺序为 src/run.py suffix，完成后 DISPATCH_STOPPED，然后 tests/closeout.py audit（末次只读对账、全量跨目录复核、成本分摊双核、生成原始事件路径与独立回执路径及匿名引理采纳候选）。src/reuse.py --view 查看剩余人工去重，data/reuse_review.tsv 三列为指纹、0 或 1、理由。随后做 tests/disagreement.py、src/input_diag.py。只有四层核对无误才可运行 tests/closeout.py close。它在两处写 STAGE2_CLOSED 并测试十个调度入口在凭据前阻断。
关闸后尚需编写并执行零付费先验分析（docs/PRIOR_ANALYSIS_PLAN.md 已预备）、绘图、报告、封存检查与交付。严禁使用先验分析重新选择主样本或发起 Stage 3 调用。原封存哈希校验必须再做。中断时要保留已成功的原请求，不对已经成功的席位重复收费。
