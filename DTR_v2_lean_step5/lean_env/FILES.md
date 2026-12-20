# 验证运行时

`./runlean Smoke.lean` 启动本机固定版 Lean，清空环境变量，仅显式传入最小路径、隔离 HOME 和临时目录。依赖来自 mathlib4 的 0df444a360eaa60ab8c11dca51a86af692955474 源码和该提交的预编译归档。原机缓存仅读取，解包目标全在此目录。两个损坏包 5495e4b8f8699cbd、981011ec41d82557 在本目录由官方 mathlib4-master 缓存补回。

`./runlean --run Worker.lean < smoke.jsonl` 是受信测试入口。实际提交流经 src/verifier.py，禁止任意命令、选项、元编程、外部工具、占位证明及未授权依赖。Lean 解析受限单项并从同一只读导入环境重新构建每条提交。每条结果检查声明类型、闭项、sorry 和传递公理。正常运行不应将原始模型输出作为 Lean 文件或传入内部 raw 接口。

隔离采用本地编译器子进程、去凭据环境、全新前端与不可变初始环境。主机拒绝嵌套 sandbox-exec，不能据此声称为硬件、容器或额外的 OS 断网沙箱。信任本机 Lean/Mathlib 版本及其内建 tactic。验收用独立第二次调用核对。
