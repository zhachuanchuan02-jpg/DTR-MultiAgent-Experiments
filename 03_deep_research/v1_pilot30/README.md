# Deep Research v1：本地多跳查证（30 题，已改版为 v2）

把 30 道四跳题的段落混入 554 篇共享文档库进行 BM25 检索。事后审计发现混合大库检索盲区、强制追搜门控和 180 秒超时导致 GPT 有 24/30 题六组全同（仅 6 题有分歧），因此留档并重做为 `v2_main50_gpt_ds`。

## 主要文件

| 文件 / 目录 | 用途 |
| --- | --- |
| [`run_gpt/report_gpt_main.md`](run_gpt/report_gpt_main.md) | GPT 30 题结果报告 |
| [`run_ds/report_ds_main.md`](run_ds/report_ds_main.md) | DS 30 题结果报告 |
| [`build_pool.py`](build_pool.py) | 从 MuSiQue dev 构建 554 篇共享库与防泄漏题池 |
| [`bm25.py`](bm25.py) | 纯标准库 BM25 检索实现 |
| [`env_dr.py`](env_dr.py) | 本地查证工具环境与预算控制 |
| [`handoff.py`](handoff.py) | 证据包校验与猜测剥离逻辑 |
| [`run_dr.py`](run_dr.py) | 主运行脚本 |
| [`eval_dr.py`](eval_dr.py) | 确定性 EM / F1 判分脚本 |
| [`report_dr.py`](report_dr.py) | 生成中文报告 |
| [`transport_dr.py`](transport_dr.py) | GPT 与 DS 双后端传输层 |
| [`pool/`](pool) / [`gold/`](gold) | 题池（无答案）与独立金标目录 |
| [`test_dr_offline.py`](test_dr_offline.py) | 离线单元测试 |
