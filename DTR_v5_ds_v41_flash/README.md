# DTR v5 · DeepSeek v4.1 Flash

所有命令在本目录执行，使用系统 Python 3.9+。只在调用时读取用户指定的本地配置，密钥不进入子进程参数。模型输出只保存可见答案与 usage。首个连通性测试保留完整的简短响应。不要把请求头、配置文件或环境变量写进日志。

* `python3 run.py probe` 执行或恢复 36 题前缀和 4 个 on0。仅在没有对应回执时调用，按请求摘要复用落盘记录。崩溃发生在供应商扣费与本地原子写入之间时，无法保证供应商恰好计费一次。
* `python3 progress.py` 看实时调用数，`python3 audit.py` 在跑完后检查回执、轮次、前缀快照、卡片和证明记录。
* `python3 history.py` 从历史主块读取统计。`python3 provenance.py` 校验 V4 原档。`python3 build_pool.py` 独立复查语句，需串行于实验，不与 probe 或 main 同时启动。语句检查中的占位只用于类型提取，不能产生解题成功记录。
* `python3 run.py main` 是付费主实验入口。须先审核方案，将确定的三题源入组数写入 phase2.json 的 entry 字段。初次块使用 150 题，每个二席掩码 25 题。每对抽 3 题完整重测。每次重新生成后缀，复用同一前缀。若个别题源不足，保留前缀并停止，不擅自跨源补题。

V4 主实验 protocol.py、WorkerExact.lean 原样复制。verifier.py 仅适配路径、版本检查与本机进程池。题库与 V4 原始档案只读。依赖本机 V2 预编译 Mathlib。V4 的 CLI 禁工具前导不传给 HTTP 模型，使用原始 system/user 二段消息。API 无工具。卡片按 V4 的字符上限。每席完整判定见 probe/rounds，按调用保存的原始 usage 见 probe/calls。没有提交证明、语法策略拒绝、超时与 Lean 实际报错保留不同分类。
