# Gate 1 本地交接记录

- 唯一工作目录为此项目。DTR_v1 全程只读。当前用户指令优先，只做 Stage 0 和 Stage 1，超出 Gate 1 必须等待 Gemini 和用户讨论，绝不启动 Stage 2。总预算 300 CNY，Gate 1 累计不超过 35 CNY。所有费用按 logs/billing.jsonl 首行 109.5799 CNY 的增量计，其他表仅作归属。严禁输出凭据、HTTP 正文报错或私密账户字段。
- 使用本地 .venv/bin/python -B 及 lean_env/runlean。学术判断已读。无派工需要。环境、邻文、正负夹具、100 题独立 CLI 静态检查已完成。基线、所有日志、校准/预留分区及变更见 PROGRESS.md、docs/、data/gate1_plan.json。只有 data/calibration.json 的 14 题可以付费。预留 86 题不可用于生成。
- 执行状态依据 logs/runs、logs/calls、logs/transmissions、logs/batches.jsonl 与费用监控，禁止同一题臂重复付款或覆盖。运行中有进程锁，单个已返回响应由题、臂、轮、席及请求哈希锁定。先核最后一个账单和未决发送。校准生成在 src/pilot.py 的 calibrate 分支，后缀要等全部前缀完成，由 src/inspect_set.py 根据前缀盲选三个未解快照。检查预算后才在 inspect 分支逐块运行相同的 7 臂。
- 结算时注意账户金额与 token 独立更新，还会出现缓存读数回退。不要累加正增量。比对回执逐项累计及最后稳定读数。费用按可确认的结算窗口和 token 归属，区分实付和估计。阶段末先关 Gate 1，再执行输入回放、独立 Lean 重验、统计复查和门禁包。
- 当前首题提示原样，余题为明确原命题语法的格式 2。冻结后不要改变 team.py，快照绑定它的 SHA-256。脱机复核入口 src/boundary_audit.py、src/clean_audit.py、src/metrics.py、src/meter.py，无网络推理。完成并验证后交付 PROGRESS.md、GATE1_BRIEF.md 及附件，在门禁停下。
