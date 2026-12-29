# 02 Python 修 Bug 跨领域验证

使用 24 道真实开源 Python 多文件修 Bug PR（Click 11、Jinja 8、marshmallow 5），判分标准为旧测试与隐藏官方回归测试全过。

| 目录 | 说明 | 核心结果 |
| --- | --- | --- |
| [`round1_2x2_pilot24/`](round1_2x2_pilot24) | 第一轮 2×2 交接对照 | `C_tip_only 5/24` · 老手 `7/24` · `C_fact_off 7/24` · `C_fact_only 8/24` · `C_both 8/24`（13 题老手空交） |
| [`round2_verify_ladder24/`](round2_verify_ladder24) | 第二轮验证阶梯（先写复现测试再修） | 老手 `17/24` · 严验证 `17/24`（23/24 补丁照搬、救回 0/7） · 松验证 `19/24`（救回 2/7） · 不传 `19/24`（救回 3/7） |
