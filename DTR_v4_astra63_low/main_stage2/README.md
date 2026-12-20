# DTR v4 阶段 2 · 方案 B 运行手册

本目录只负责阶段 2。在线模型固定为 `gpt-6.3-astra`，推理强度固定为 `low`。在线执行仅限用户在独立的普通 macOS zsh 主动启动。Codex 托管环境只运行下列离线验收，不运行任何在线命令。不要清除防护标记、删除证据、放宽参数或另开代理代跑。

## 追加候选与生效条件

原池 V4M 的 120 道题已筛完，960 席保留。未解 49 道，按 alg、num、fun、dis 依次还需 10、6、5、2 道。用户已批准追加 80 道候选。原 A 的对象摘要持续用作请求身份。补池文件、附加顺序、筛选证据、原配置及程序变更由 `locks/A.expansion-v1.json` 登记，接在重连及超时修订之后。

`expansion/` 中的私有索引与验收记录不可投喂模型。两类题源的分配按域固定，域内按新批次来源比例计算缺额，用原 H 规则打破平局，域序 alg、num、dis、fun，跳过已用尽的队列。追加编号采用 121–200，域序从 31 起。各域满 18 即停，只有缺额域耗尽时才从剩余队列按总序补足。若 200 道仍不够，再次以 4 停止。V4M 和 V4X 的组内差异属于探索性敏感性分析。两批候选的抽样规则不同。

补池用 Lean 4.33.1 做声明检查和十种单策略试验。失败记录仅表示这些策略没解出该题。选材偏向长参考解和结构较复杂的题目，未对所有原始形式化陈述做真值证明。禁止用原池 140 题的历史最近邻分数代替新题与 440 题的直接比较。

修订登记与派发生效分开。没有 `expansion/activation.json` 时，宿主不得续跑。独立排重输入为 `expansion/v3_exclusions.jsonl`，权限 0600，每题一行，必须覆盖 440 个唯一 id，附 name 或 names、所有 alias、decl_sha、type_hash、binders 和 goal（或两个规范化 shape 字符串）。只接受单独提供的索引，程序不进入旧仓。核实本地数据后，离线执行 `python3 -B main_stage2/expand_stage2.py activate`。该动作核对结构近似、旧账本与候选签名，完成后只归档原停机占位，不重置额度或删除旧证据。若已有生效记录，无需重复执行。检查点仍在 960 席时，`python3 -B main_stage2/expand_stage2.py replay` 可只读复核。

补池启动时按最多 200 道预留，锁 B 之后按实际筛题数计算。前 3 段按 35/60 复核，第 4 段按 42/68 复核。第 4 段在周占用 33% 时未通过整波预算预测，只产生一次心跳，提交数仍为 960 席。原停机记录与扩池激活文件保持不变。

经用户批准，`locks/A.wave1-43-v1.json` 追加在扩池修订之后，从第 5 段起仅调整第一波净增上限为 43 个百分点。总线仍为 68%，保留原 21% 基线、整波预留、2 个百分点预测余量和 1 个百分点安全保留。当前窗口有效硬停线为 min(21 + 43, 68) = 64%。在 960 席处，最多仍需 4,960 席，启动要求余量至少 4,960 × 5 / 880 + 2 ≈ 30.1818 个百分点。周占用读数 33% 可通过这一项，34% 将被拦截。实际以宿主新心跳和所有门禁为准。

## 离线复现

```zsh
cd '/Users/chen/cc随手做/DTR_v4_astra63_low' &&
python3 -B main_stage2/test_offline.py &&
python3 -B main_stage2/prepare.py --freeze-plan &&
python3 -B main_stage2/run_stage2.py --dry-run --mode wave1 &&
python3 -B main_stage2/run_stage2.py --dry-run --mode wave2 &&
python3 -B main_stage2/run_stage2.py --dry-run --mode all
```

使用系统 Python 3.9 或兼容版本、macOS CoreGraphics 与 CoreText、已安装的 Lean 4.33.1。Lean 包装器只读原有 Mathlib 编译缓存，不运行 Lake，不下载依赖。若唯一允许的 DTR_v2_lean_step5/lean_env/mathlib/.lake/build/lib/lean/Mathlib.olean 不可读，验收和正式冻结都会停止。须先使原缓存恢复可读，再从头执行离线复现。合成夹具中的试锁一律标作 synthetic fixture only，不能充当锁 A。禁止从任何旧项目另取题目、参考解或脚本。测试入口先安装拒绝网络和任意外部程序的审计钩子，仅放行新 Lean 包装器指定的两种校验。完整两波、all、中断和故障使用合成题面与模拟时钟。合成图表保存在 `tests/synthetic/` 下，报告与图均明确标识，不计为实测。临时夹具随测试清理。完整验收写入与源码摘要绑定的 tests/qualification-*.json。实际冻结会检查该记录，离线冻结和干跑均不建立真实基线。

## 宿主运行

在独立普通 zsh 选择一条路线。启动前留足磁盘空间、保持电源与网络稳定，避免同时消耗同一账号额度。请保持当前版本的本机 CLI 和已配置的宿主登录环境。引擎不读取认证材料，仅根据本次心跳线程查找对应限额字段。锁 A、代码、启动参数、输入或运行时有漂移时停止核查。所有辅助调用也计入实际支出。

### 默认第一波

```zsh
cd '/Users/chen/cc随手做/DTR_v4_astra63_low' && python3 -B main_stage2/run_stage2.py --live --mode wave1 --resume --max-inflight 16 --lean-workers 4 --max-delta-pp 43 --max-used-pct 68 && python3 -B main_stage2/audit_stage2.py --scope wave1
```

首波只允许原窗口。净增 43 个百分点或总占用 68% 先到即停。完成后核对 `locks/B_enrollment.json`、`locks/C.json`、`PROGRESS.md` 和 `audit/wave1_certification.json`。应为 72 个入组摘要、4,320 个主后缀席、5,760 个未派发键、零重测。确认部分证书后停下。原探针窗口预计于北京时间 2026 年 12 月 22 日 07:40:25 重置，日期只作参考。

### 第二波分段续跑

旧窗仅限 C 所指的 1797896425，允许部分工作，免全量启动预测。98/98 使总占用上限主导，保留 1 pp 安全余量，观测到 97% 即暂停，排空在途后记录停止原因并以 2 退出。心跳间其他用量仍可能使实测值跳升。

```zsh
cd '/Users/chen/cc随手做/DTR_v4_astra63_low/main_stage2' && python3 -B run_stage2.py --live --mode wave2 --resume --old-window-prerun --max-inflight 16 --lean-workers 4 --max-delta-pp 98 --max-used-pct 98
```

北京时间 2026-12-22 07:40:25 后核验新心跳，按新窗首样本累计 +50 pp / 总量 65%，重新检查全部剩余席位预测加 2 pp。只允许一次旧转新。wave2 审计覆盖完整账本 L1–L3，单独存证，保持盲态。

```zsh
cd '/Users/chen/cc随手做/DTR_v4_astra63_low/main_stage2' && python3 -B run_stage2.py --live --mode wave2 --resume --require-new-window --max-inflight 16 --lean-workers 4 --max-delta-pp 50 --max-used-pct 65 && python3 -B audit_stage2.py --scope wave2
```

### 替代路线

```zsh
cd '/Users/chen/cc随手做/DTR_v4_astra63_low' && python3 -B main_stage2/run_stage2.py --live --mode all --resume --max-inflight 16 --lean-workers 4 --max-delta-pp 70 --max-used-pct 80 && python3 -B main_stage2/audit_stage2.py --scope final --stats-both && python3 -B main_stage2/plot_stage2.py --certified-only --finalize-report
```

只适用于从未启动分波方案且已进入下一满额窗口的实验。起始占用至多 5%，净增 70 个百分点或总占用 80% 先到即停。连续模式仍写 A、B、C 三个锁，恢复使用原始基线。不能从分波路线切换过来。

## 暂停与恢复

|退出码|含义|处理|
|---|---|---|
|0|指定范围完成|按对应阶段核对清单。重复完成命令只读回放，不再请求。|
|2|窗口、限额或冷却停止|检查 `quota/` 的停机记录和最新观测，禁止调高限额。|
|3|安全、证据、协议或参数错误|检查异常键、请求与回执，先核账，不自动重买。|
|4|不足 72 题或需书面修订|保留缺口表，等待确认，禁止自行降样本量。|
|其他非零|工程异常|保留现状并诊断基础设施与原件。|

纯离线盘点命令如下。

```zsh
cd '/Users/chen/cc随手做/DTR_v4_astra63_low' && python3 -B main_stage2/audit_stage2.py --scope partial
```

Ctrl-C 或 SIGTERM 会停止放行，等待在途与验真并保存部分轮。先让在途完全退出，停止原因解除且有授权时重复原模式命令。已交付但未验真的席只离线重验。意图无回执、部分交付、异常退出、工具事件、用量缺失或线程冲突都需人工处置。不要手工清理单席或修改已封存文件。停止记录不可抹去。可明确确认没有交付的 429 才准以相同输入多尝试至多三次，冷却 15/30/60 秒加抖动并遵守服务端更长等待。窗口变更或异常回落不得重置预算。

若第一波未完成即过期，须先有用户单独书面批准。批准限于同一计划和未完第一波，另行批准后新窗使用 43/68 上限，并在 `quota/approved-wave1-<原重置秒>.json` 预先追加仅含 `plan_sha`、`expired`、`action`、`delta`、`cap`、`approved_by_user` 的同意记录。该记录的计划摘要须与 A 一致，动作为 `continue unfinished wave1 only`，原重置秒、两个阈值为数值，同意字段为真。程序不创建授权。第二波仍须再观察不同的新窗口。只有日期变化、占用降低、重启进程均不足以切换窗口。

## 设计和账本

- `prepare.py` 首先复核 §1 的文件与对象哈希，再提取匿名分层索引和摘要。H 按版本、池 SHA、标签和参数的规范 JSON 计算。半清对是两位字符串，域为 alg/num/dis/fun，副本序从 1 起，主块与重复块使用 primary/repeat。掩码采用预排顺序的前 k 席。四席分配沿用原始主池行号。重抽轮号和层内抽取序号从 0 起。索引摘要逐次顺序拼接一基槽号字节。
- 第一波按四域批次完整跑两轮前缀。每个域先各取最早 18 个全败题，耗尽后按主序补缺，不改真实领域。固定 72 题后生成 B，每题每臂三轮四席，首胜不早停。全项目正式席等于 8S + 10,080，补池后 S 为 143 至 200，首波总席数为 5,464 至 5,920，含已付的 960 席。第二波为 5,760 席。未使用的候选不计算开销。
- 轮 3 只清指定私有字段，保留 C0。轮 4、5 的 on 臂再看本臂上一轮其他三席的卡，off 臂不增加新卡。同轮四席先冻结再派发。输入只含协议、匿名目标、席位角色和允许的记忆。私有 FACT 不通过 TIP 传播，公开 FACT 只显示命题，使用时重编依赖。可疑标签隔离，完整参考解片段库不可用。
- `state/intents/`、`calls/`、`state/barriers/`、`rounds/`、`frozen/`、`quota/` 是私有证据区。每一物理尝试单独保存请求、原始事件、脱敏错误和回执，另以回执摘要关联验真记录。未知用量和截断保留未知。心跳与冒烟独立计入物理总成本。严禁发布私有日志、题源映射、原始回答与参考解。
- 默认四题公平轮转、十臂独立、最多 16 在途，约 0.45 秒错峰，限流降至 12/8，4 个 Lean 进程。它们依次冷加载同一只读编译缓存，就绪后并发验真。只将导入的 Mathlib 环境标记为进程内常驻，每条任务从这个基准环境重新开始。冷启动期间尚未派席。信用数按物理派发计，前缀每批至多四题，后缀至多 120 席，10 分钟先到亦检查。接近停线 2 个百分点内至多 16 席，留 1 个百分点。每次恢复按当前余量核验剩余席估计加 2 个百分点，止损无法保证两次观测之间绝不超额。
- 验收独立运行。L1 从原始回复与历史验真重建因果输入，L2 复核费用、心跳和时间线，L3 重新编译全部成功和规定的失败样本，任何真假翻转扩大到全量并冻结。L4 由 JSONL 与新验真结果、认证轮与 SQLite 两路独立计算，核对整数、分数、NA 位置和十二位 half-even 规范值。所有版本存入 `audit/runs/`，部分证书不能发布。
- 主要推断限于 on2 同时优于 on0、on4 的单侧精确 McNemar 交并检验。六个 Γ 是通信差之差，按整题、实际领域分层重抽 20,000 次，中心化双侧检验和 Holm 校正。重测的不确定性按 12 题整块重抽。其余机制指标为探索性。含前缀单臂部署和提前停只作反事实描述，项目账中每个前缀只付一次。
- 完整结果在 `results/aligned.json`、`figures/`、`STAGE2_REPORT.md`。由本机在 main_stage2 内执行 `shasum -a 256 -c SHA256SUMS` 可复核最终归档。审计原表与四层证书仅供内部核对。任何阶段 3 均需另行批准，本程序不启动后续阶段。
