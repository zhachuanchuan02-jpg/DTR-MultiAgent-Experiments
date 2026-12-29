# Python 修 Bug 第一轮：2×2 交接对照（24 道真实 PR）

从 Click（11 题）、Jinja（8 题）、marshmallow（5 题）挑选 24 道多文件修 Bug 题，按“旧测试 + 隐藏官方回归测试全过”判分。

结果：只传嘴上猜测 `C_tip_only` 5/24（最低）、老手 7/24、啥都不传 `C_fact_off` 7/24、只传跑通结果 `C_fact_only` 8/24、两样都传 `C_both` 8/24。但 13/24 题老手空交、0/24 题写出复现测试，样本不足以定论。

## 主要文件

| 文件 / 目录 | 用途 |
| --- | --- |
| [`run/report_code_2x2.md`](run/report_code_2x2.md) | 第一轮结果报告 |
| [`pool24.json`](pool24.json) | 24 道真实修 Bug 题清单 |
| [`run_code_2x2.py`](run_code_2x2.py) | 实验主运行脚本 |
| [`eval_hidden.py`](eval_hidden.py) | 隐藏官方回归测试评分脚本 |
| [`report_code_2x2.py`](report_code_2x2.py) | 生成结果报告 |
| [`isolation.py`](isolation.py) | Seatbelt 隔离沙箱配置 |
| [`screen_pool.py`](screen_pool.py) | 题池基线筛选 |
| [`candidates.py`](candidates.py) | 候选 PR 列表 |
| [`transport.py`](transport.py) | 模型调用封装 |
| [`test_code_offline.py`](test_code_offline.py) | 离线单元测试 |
