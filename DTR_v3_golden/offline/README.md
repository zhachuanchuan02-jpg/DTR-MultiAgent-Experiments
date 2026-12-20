# 仅供离线核验

[verified_witnesses.jsonl](verified_witnesses.jsonl) 为正式入库题的本地证明，按题号与 [声明](../audit/statements.jsonl) 对应。proof 保存以 by 开头的完整证明项，nonempty_body_lines 是去掉首行 by 后的非空物理行数，key_tactics 为从证明中识别出的主要策略词，另有证明 SHA-256、类型指纹和经内核检查的公理列表。行数受写法影响，不能视为最短证明或模型难度真值。

refs 是本次撰写的验证草稿集，含复核后淘汰的题。work 与 drafts 保存构建过程、失败尝试和预检记录。它们不决定正式试验的成员资格。正式分区仅以 [锁定清单](../pool/lock.json) 为准。这里以及 audit、logs、scripts、lean_env、pool 里的文件均不应挂载到求解侧。

未来在获准的阶段，只把 solver 目录中该阶段的一份纯题面副本交给无项目读取权限的求解进程。试水只能使用 probe10.jsonl。其他分区尤其是留出集须保持隔离。禁止向求解方提供本地证明、策略、长度、原库解答、反馈、元数据、审题报告或跨臂记录。
