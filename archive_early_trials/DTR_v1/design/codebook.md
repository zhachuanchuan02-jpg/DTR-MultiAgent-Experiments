# 盲标与日志字典 v1.0

## 标注单元

对每个题族先冻结一个前缀标注文件，再独立处理后缀。标注者只看题目、获准输入片段、公开提交动作与验证器结果。遮蔽处理、成本、种子、研究假说和终局汇总。无法从可见材料判断时使用 UNK，不补写隐含心智。

| 标记 | 判定 | 排除或边界 |
|---|---|---|
| PROGRESS | 通过校验且命中题目预列的新子目标、必要构件或固定功能组 | 重命名、无关恒真式、复述题意不算 |
| ERR | 同目标规范形、首个阻塞错误类别、失败动作和涉事对象相同 | 同名编译错误但目标有实质改变，另编码 |
| PATH | 主分解、关键转化、证明范式及实际依赖 | 变量、tactic 同义改写、行序和自报标签都不充分 |
| REUSE | 可信验证器确认产物实际依赖先前引理 | 提及但未使用记 MENTION。重证记 REDERIVED |
| PUBLIC | 条目已出现在该席输入并可追溯到发出者 | 写上板但被截断者记 NOT_SEEN |
| SPILLOVER | 同一未处理席对照自身在两臂中的产出及成功 | 仅凭一次成绩差不定义为信息因果链 |

建议错误大类依次为 FORMAT、TYPE、UNRESOLVED、GOAL、ARITH、MISSING_PREMISE、TIME、OTHER。Infrastructure 单列，不作错误学习。程序域以公开错误样例、异常类和 I/O 契约编码。签名归一化版本及规则哈希在看后缀前锁定。

路线初始类别为代数正规化、消元或代入、序与界、归纳或递推、构造、反证、同余或整除、组合计数、几何或分析变换、可验证库定理归约、其他或不可判。代码使用不变量、状态转移、复杂度及范式。最终路由由主动作与锚点组成。不同主类可合并为同一数学路线的多个实现，须给一个明确的共同依赖或等价转化理由。若无共同证据保持 UNK，不以文本相似度投票。

两位标注者用不同匿名作业文件，至少 20% 题族按 hash 盲复标。复标层按模型与域独立选择，取 SHA-256("blind|" + family_id) 字典序前 ceil(0.2 n) 题。先保存原判再仲裁。记录原始一致率、Cohen kappa、类别混淆表、可编码率与分臂缺失率。若所有判定同类使 kappa 分母为零，标 NA，按不可依赖处理。引理复用先以 ID 判，再在已复核子集中做人类等价性敏感性分析。

## 六层持久记录

| 表 | 主键 | 必须字段与约束 |
|---|---|---|
| manifest | run_id | study_cell、phase、data_revision、data_sha256、split、license、model_id/revision、tokenizer_sha256、chat_template_sha256、temperature、top_p、top_k、reasoning_mode、precision、seed_root、backend、device、driver、image_digest、config_sha256、verifier_revision、environment_hash、allowlist_hash、timeout、price_table、cost_calibration、clock、concurrency、analysis_revision |
| screen | run_id + family_id + pre_rep | source_id、domain、stratum、difficulty_source、rank、normalized_target_hash、semantic_review、duplicate_group、contamination_flag、admissible、exclusion_reason、pre_id、prefix_success、prefix_cost、eligible、strict_stall、pre_error_set、pre_diversity、verified_knowledge_count、technical_status |
| snapshot | snapshot_id | pre_id、checkpoint_round、state_sha256、role_map、C0_hash、W_hash[4]、private_hash[4]、visibility_hash、closure_manifest、environment_hash、prefix_events_hash、read_only_uri、eligibility_digest |
| job | snapshot_id + deal_id | phase、block、g、k、mask、mode、order、reset_seats、seeds[3][4]、branch_root、quota、scheduled、attempt_no、technical_reason。mask 的第 i 个低位代表席 i |
| events | deal_id + attempt_no + round + seat | 见 event.schema.json。每个成功恢复的作业有 12 行，首轮同步，所有支出可回算 |
| outcomes | family_id + snapshot_id + job_id | cell、phase、block、g、k、mask、slot_hits、status、first_round、cost_to_first、cost_total、wall_s、observed、derived、grade_hash、analysis_set、anomaly_ids |

前缀也记四席三轮，使用 pre_id 代替 snapshot_id，g=1，mask=0，block=0，stage=pre。失败行必须带状态。金额字段统一美元，计时为秒，token 为整型，时刻为 UTC ISO 8601。保存两个计费视图，实际实验含全部重跑，政策估计按唯一完整尝试的首个成功屏障截断。若后端单次评分，总价另加验证器和预处理费用。

## 主要分析 CSV

输入一次只含一个模型与任务域。按研究单元每行一条实跑作业，列固定为 cell,family_id,snapshot_id,job_id,mode,block,g,mask,slot_hits,status。job_id 取 example_jobs.json 的 id。mode 为 normal 等。slot_hits 按 0、1、2、3 席排列，文本如 0100，绝不可由表格软件自动转整数。status 仅 ok 的完整数据用于配套参考脚本。未恢复缺失必须另按第 4.14 节做界限分析，不能由删除缺失行制造完整数据。实际研究先与全体筛查和计划对账，脚本另需 eligible 文件，每行一个合格 family_id，不含标题。

先导与主试验分开，不并入同一推断。先导密集块、技术负对照、后缀重复及拼接结果都不可充当独立题。记录中的所有内容哈希使用小写 SHA-256。未显示值以 null 表示，避免混淆未记录、没有证据及数值零。

## 冻结名单、分配表及复核

在每个先导或正式格完成前缀并冻结筛选后，按原顺序取规定数量的题族。写出 frozen.csv，列依次为 family_id,snapshot_id,bridge_eligible。snapshot_id 必须是实际快照的 64 位小写 SHA-256。第三列用 0 或 1，P1 和代码格一律 0。数学 P2 的 1 表示冻结时已有满足第 4.7 节要求的卡，最先 120 个符合者纳入。eligible.txt 按相同顺序仅列第一列的值，不含表头。

allocate.py 的 draw 只用于一次实际分配。按题、块、剂量用 SystemRandom 抽掩码，其后独立打乱每题的实际作业，存入 allocation.json。已预抽的掩码也用于密集块的先导测算和诊断匹配。分配文件不能覆盖，需在后缀开始前把冻结表原始文件哈希、allocation.json 中 body 的规范 JSON 哈希和代码版本另行存证。内置哈希只检测意外改动。导出作业前须与独立存证核对。export 为确定性重放，无需重抽。分配日志、作业表和独立名单三者不可由结果反推。正式评估需先核对 eligible.txt 顺序、事件、运行尝试、作业表和冻结表的一致性。

analyse.py 读取单一研究格的完整结果和原分配表。每个题族、快照、作业与预分配逐一对账。合成试算用固定生成器与 --example，不得作随机试验。composition_diagnostic 的键 1、2、3 对应内部剂量。projected 是按同一掩码取纯团队中八条席位结果的逻辑或。net_change 是实测减参照，等于 gain 减 loss。变化席比例以 4 为分母。rescue_vs_union 和 loss_vs_union 参照任一纯端点获胜。该分解不作追加主检验。

某个 P2 作业重放仍失败时，完整保留对应行，status 写 missing，slot_hits 为空。不能用丢行代替。missing_bounds.py 对主要五档的中间臂按 0、两端按 1 填充，再反向填充。未知改成不利值只会使赢数不增、负数不减。精确二项单侧 p 随赢数不增、随负数不减，取两端最大值与 Holm 调整都保持此方向。故最不利配置给出保守的主假说敏感性判断。complete_main_blocks 给五档齐全者的结果，stable_H3 取完整主块和最不利配置均通过的剂量。该程序不修复次级结局或违背随机化的实施。

replan.py 只读独立的 P1 输出或指定的规划情景。取第一块每档一个预抽掩码，按六对不一致率的各自单侧上限取最大值，最低按 0.30。这一数值是保守情景，未把各上限解释为同时置信域。前瞻性扫描从 600 起每 10 个一档，最高 5,000。双侧共同优势的规划下界来自两个单端功效之和减 1。若题量不足，应报告可估精度或修改研究等级。脚本不自行扩样。

