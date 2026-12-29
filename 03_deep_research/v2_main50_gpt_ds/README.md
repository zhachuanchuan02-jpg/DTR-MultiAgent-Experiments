# Deep Research v2：本地多跳查证（10 冒烟 + 50 正式，GPT + DS 共 100 题）

针对 v1 缺陷升级：每题独立 20 篇匿名文档、1,140 篇非末跳文档（含干扰段）零答案泄漏、210/210 逐跳可检索进前 5、取消提交门控、老手提交 2–4 句自由推理笔记（禁编号与 12 词原文重合）、统一时间/括号年份/千分位格式判分。

结果（100 题合并，错题 48 道）：不换人照搬错答案 42/48（87.5%）、纠错 1/48（2.1%）；只看原文照搬 26/48（54.2%）、纠错 7/48（14.6%），但误改对题 4 道；总分只看猜想 58/100、只看原文 55/100、不换人 52/100（均未过 0.05）。

## 主要文件

| 文件 / 目录 | 用途 |
| --- | --- |
| [`run_gpt/report_gpt_main.md`](run_gpt/report_gpt_main.md) | GPT 50 题正式报告（300/300 有效交卷） |
| [`run_ds/report_ds_main.md`](run_ds/report_ds_main.md) | DS 50 题正式报告（299/300 有效交卷） |
| [`run_gpt/report_gpt_smoke.md`](run_gpt/report_gpt_smoke.md) | GPT 10 题冒烟报告 |
| [`run_ds/report_ds_smoke.md`](run_ds/report_ds_smoke.md) | DS 10 题冒烟报告 |
| [`build_pool.py`](build_pool.py) | 构建每题独立 20 篇、零泄漏、逐跳可检索题池 |
| [`bm25.py`](bm25.py) | 纯标准库 BM25 检索（返前 5 + 15 词预览） |
| [`env_dr.py`](env_dr.py) | 无门控工具环境、不对称预算与专用最终交卷回合 |
| [`handoff.py`](handoff.py) | 原文全等核验与推理笔记清洁校验 |
| [`run_dr.py`](run_dr.py) | 串行主运行脚本（含独立文件锁与断点续跑） |
| [`run_parallel.py`](run_parallel.py) | 题间多线程并发运行脚本（GPT 50 题使用 6 路并发） |
| [`eval_dr.py`](eval_dr.py) | 确定性格式标准化判分、照搬率与纠错率统计 |
| [`report_dr.py`](report_dr.py) | 生成中文报告 |
| [`transport_dr.py`](transport_dr.py) | GPT 与 DS 双后端传输层（300s 超时重试、脱敏检查） |
| [`pool/`](pool) / [`gold/`](gold) | 题池（无答案，含 `manifest.json`）与独立金标 |
| [`test_dr_offline.py`](test_dr_offline.py) | 36 项离线单元测试 |
