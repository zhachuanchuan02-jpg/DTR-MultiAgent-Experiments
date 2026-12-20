# 本地 Lean 4.33.1 验证器

[runlean](runlean) 固定使用本机 `/Users/chen/.elan/toolchains/leanprover--lean4---v4.33.1`，通过只读搜索路径复用相邻项目 `DTR_v2_lean_step5/lean_env/mathlib/.lake/build/lib/lean` 和编译好的依赖。没有触发 lake 更新或下载。Lean 子进程使用清空后的环境、本目录的 home、tmp 及两个 Lean 线程。版本和提交见 [本机版本输出](../logs/lean_version.txt)，Mathlib 采用 v2 已登记的提交 `0df444a360eaa60ab8c11dca51a86af692955474` 和同版本工具链。

- [路径 A](Check.lean) 一次导入 Mathlib，每道题及每次单策略尝试都从相同的初始环境开始。先核查含原绑定参数的 P → P，再取出参数和 P 组成类型指纹。独立证明项须由一个 by 块构成，其定理类型须与完整原目标一致。对证明和值检查开放变量、未解占位符、sorry 和传递公理依赖。
- [路径 B](Independent.lean) 由普通 Lean CLI 编译 [PoolStatic.lean](PoolStatic.lean)。先形成含所有参数的整体命题 Q，核查 Q → Q 的恒等证明并读取其定义域指纹。每个声明结束后恢复环境，避免前题参与后题。检查器使用局部命名空间。两路均用固定定理名 DtrGoal，使编译器为元组模式生成的匹配器名相同。两路共用 Lean 内核与库。
- 两个恒等证明只负责声明与类型核对。真正解出目标的证据来自独立的 [本地证明项](../offline/verified_witnesses.jsonl) 和 [核验结果](../audit/proofs.jsonl)。禁用自动隐式变量，限制 450,000 heartbeats 和递归深度 2,000。任何资源异常均不能充作单策略失败。
- [夹具](smoke.jsonl) 中故意包含被禁占位符、非白名单公理、追加命令及错误目标。它们只有在被正确拒绝时才算通过。正式题面和已入库证明不能包含这些内容。测试的是受限的本地证明代码，未提供执行任意不受信任代码的操作系统沙箱。

在项目根目录执行以下命令可复核。第一条直接显示本机工具链，第二条测试恒等式正例。第三条全量重新检查两个路径、核验夹具、完整证明和十种策略。加 `--quick` 时只复核夹具和 16 道探针的路径 A。复核命令不覆盖正式验收记录。

```sh
./lean_env/runlean --version
./lean_env/runlean Smoke.lean
python3 -B scripts/recheck_lean.py
```
