# 高难 Lean 4.33.1 探针

在宿主 zsh 中运行。Python 3.9 以上，只用标准库。复用本机固定版本 Lean 和相邻 v2 的 Mathlib 只读缓存。所有探针产物留在本目录，非 ephemeral 心跳由宿主 CLI 自行写入会话目录。

```zsh
cd '/Users/chen/cc随手做/DTR_v3_golden/hard_probe_astra63'
python3 -B run_hard_probe.py --dry-run
python3 -B run_hard_probe.py
```

最后一行会真实发送请求并在完成或触发额度停发后自动复编、写报告。单独重审已有运行可执行 `python3 -B audit_and_report.py`，它不发模型请求。查看 `PROGRESS.md`、`HARD_PROBE_REPORT.md`、`audit/per_question.json` 和 `audit/independent_certification.json`。离线交付时不生成虚构的实测结果。

## 运行约定

- A 按 H01 至 H24，每题固定两轮四席，成功也跑满。两题并发，每题每轮完成后才传递反馈。B 对 A 未解题分领域轮取，领域内用固定哈希打破平局，最多八题。每题每档重新加载同一冻结前缀，清空 0、2 或 4 席私有状态，保留旧公共板。on 自后续第二轮起接收另三席新卡，off 不接收。六档每档三轮四席，档间不互传。每个席次都是独立 ephemeral 请求。
- 满额共 192 至 768 个有效席次。正常无中断时基线心跳一次，A 每四题一次，B 每四题及最后不满四题的尾批一次。阶段末和全程末复用同一时点心跳。周窗口取本次心跳线程匹配的 10080 分钟记录。增量达到 6 个百分点、总占用达到 14%、窗口变化或读数回退时停发并写 audit/quota_stop.json，退出码 2。缺失新读数会报错并阻止继续派题。批间检查可能在发现前越线，尤其 B 每四题有 288 席。
- Ctrl-C 请求在轮次边界暂停。重新执行同一命令会保留初始基线、刷新心跳、复用完整回执和已提交轮次。存在停发记录时不会继续派发。限流或超时且无完成事件时最多重试三次并降到单题并发。缺回执、校验不符、未知事件、工具事件等异常中止，避免重复扣费或把异常计为未解。保持 empty_cwd 为空，不要在运行期间改题、改代码或编辑检查点。
- 题目字段为 id、domain、difficulty、opens、binders 和 goal。公共声明模板为 `theorem DtrGoal {binders} : {goal} := by`。仅把声明、固定协议、席位角色和该席可见的历史传给模型。来源与人工复核在 audit 私有文件内。检查原题名、解答指纹和提示词重建一致性，不能排除模型训练记忆。Lean 验真采用标准公理白名单 propext、Classical.choice、Quot.sound。所有通过的引理和整题都会在独立导入 Mathlib 的 Lean 环境重编。
- 报告给出单席和累计观测通过率表，各预算点有分母及失去成功样本的清单。按轮计成本，思考量包含在输出中。事后筛选不能测得真正限制生成长度的因果效应。

## 离线复核

`python3 -B test_offline.py` 使用合成传输和临时目录，`python3 -B test_lean.py` 实跑 Lean。audit/test.log 中所有调用、额度和席次均为夹具。audit/headers.log、audit/tactics.json、audit/lean_fixtures.log 为本地 Lean 实测。audit/offline.json 保存输入及校验产物哈希。若需在尚未启动宿主试验的副本中重新生成题库和门槛记录，可执行 `python3 -B build_pool.py`。它按照私有映射读取两个原始快照，并用原库 manifest 排重。Valid.lean 在 Apache 2.0 许可下发布，保留其源文件中的 OpenAI 2021 版权归属。
