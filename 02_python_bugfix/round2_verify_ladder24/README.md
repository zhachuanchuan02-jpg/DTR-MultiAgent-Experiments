# Python 修 Bug 第二轮：验证阶梯（24 道真实 PR）

强制老手先写一个在原仓库确实会报错的复现测试再修 bug（24/24 均写出），随后对比三种传法：不传、松验证（只传过了旧测试的补丁）、严验证（补丁加老手自写复现测试一起传）。

结果：老手 17/24（比第一轮 7/24 大幅提升）、严验证 17/24（23/24 份补丁逐字照搬，救回 0/7）、松验证 19/24（救回 2/7）、不传 19/24（救回 3/7）。严验证 vs 不传 p = 0.625。

## 主要文件

| 文件 / 目录 | 用途 |
| --- | --- |
| [`run/report_ladder.md`](run/report_ladder.md) | 第二轮结果报告 |
| [`run/scores.json`](run/scores.json) | 24 题逐组评分明细 |
| [`run/frozen.json`](run/frozen.json) | 冻结的第一阶段老手产物与交接包 |
| [`pool24.json`](pool24.json) | 24 道真实修 Bug 题清单 |
| [`run_verify_ladder.py`](run_verify_ladder.py) | 实验主运行脚本 |
| [`ladder.py`](ladder.py) | 两阶段提示词与三种交接规则 |
| [`eval_ladder.py`](eval_ladder.py) | 对全部组别执行评分 |
| [`eval_hidden.py`](eval_hidden.py) | 隐藏官方回归测试评分脚本 |
| [`report_ladder.py`](report_ladder.py) | 生成中文结果报告 |
| [`isolation.py`](isolation.py) | Seatbelt 隔离沙箱配置 |
| [`transport.py`](transport.py) | 模型调用封装（无硬编码密钥） |
| [`test_ladder_offline.py`](test_ladder_offline.py) | 离线单元测试 |
