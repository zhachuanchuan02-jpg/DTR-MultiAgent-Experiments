# Stage 2 运行记录 01

仅执行 B+，严禁 Stage 3 付费。项目根目录的 PROGRESS.md 已列入 Gate 1.5 的 757 项清单。为保持封存，进度位于 stage2/PROGRESS.md 及根目录 STAGE2_PROGRESS.md 快捷链接。复核时使用 ../gate15/tests/original_freeze.py 与 ../gate15/tests/bundle.py 的只读默认模式。不得执行旧版写入或封存命令。DTR_v1 有 88 项摘要。

2026-12-13 UTC 23:13:40 前已通过 41 项 Lean 回归、192 个模拟后缀输入、8 个重复字段边界、432 个第 3 轮提示和两路 108 题声明及八策略筛选。计划 SHA-256 为 62a07b3908a45b43cdf58ae0d0fd39eff7cdb7016e1d588b8265e350c6dddf9d。所有付费运行均从 stage2 启动，环境 PYTHONDONTWRITEBYTECODE=1、PYTHONPATH 指向本目录的 src，解释器为 ../.venv/bin/python -B，不允许输出本机配置、凭据或网络原文。

23:13:47 完成初始对账，正式前缀运行 src/run.py prefix，记录 logs/prefix.log。首笔先前尾款实扣 0.0235，项目起点 109.5799，计入前费后的本阶段实际起算点 131.2702。账户高水位及待结、在途保护由 src/spending.py 逐批核对。计划各角色与各席等频，半清对各 6 次，重采对各 2 次。重复索引为 2、4、9、18、20、21、22、23、27、30、33、34。

逐份第三轮审查使用 src/review.py，结论记录 data/review.tsv。按已登记规则，提示直接、间接或疑似复述时整条撤下，否则原样保留。语义资料为 src/knowledge.py view、data/semantics.tsv 和 qa/sem_*.fragment。前缀收口后依次完成 src/review.py finish、tests/checkpoint.py 0、src/knowledge.py easy、src/knowledge.py cert、src/knowledge.py groups、src/seal_replay.py，再开始 src/run.py suffix。中期只检查执行与评分质量。首次主动测试已用全新 Lean CLI 重建前三题 15 项成功，15/15 通过。两条计费路径在前 48 份返回上相符。

本记录是运行中的工作说明。最终以关闸标志、封账审计和报告为准。
