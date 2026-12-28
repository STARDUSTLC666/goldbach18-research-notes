# UnarySampleKit · 一元样本与状态预算

给定两组有限的自然数，能否让一个确定性系统在第一组时刻读出真，在第二组时刻读出假？起始时刻为 0，系统有 k 个可用状态，每次沿同一函数走一步。状态可以闲置，未指定的时刻可以任取标签。

[Lean 模块](lean/GoldbachCircleToolkit/UnarySampleKit.lean)只导入 Mathlib。命名空间为 `GoldbachCircleToolkit.UnarySample`。

- `realizable_iff` 给出充要判据。对每个可能的周期 p，从第 k−p 步起，同余的时刻必须同色。相同时刻在任何地方都必须同色。若有一个周期避开所有冲突，就用最长的前缀和这个周期构造系统。`advance` 和 `output` 分别给出后继和标签。
- `periods` 枚举存活周期。最多检查 k·|正例|·|反例| 个三元组，无须逐步跑到最大的时刻。
- `small_obstruction` 证明测试失败时，至多 k 个正例和 k 个反例就足够见证失败。该上界不保证最小。
- [三个例子](lean/Examples/UnarySampleKitDemo.lean)展示了单独约束与联合约束的区别。第 59 步真、第 119 步假需要至少七个状态，七个也足够。再要求第 0 步为真，七个状态就不够了。

## 复验

Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。准备好 elan 后，在本目录运行以下命令。已有相同版本的绝对路径 `LEAN_PATH` 时也可直接运行脚本。

```bash
sha256sum -c SHA256SUMS --quiet
lake exe cache get
lake env bash check.sh
```

[逐项审计及内核重放](audit.txt)由社区工具库的 `scripts/verify_full_mathlib.py` 和 Lean 的 `leanchecker` 生成。未使用其他社区模块。若要集成，在干净的 [工具库基线](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/tree/6bad3984185e7975ac0c78807ee122c175cdc78a) 根目录对[补丁](UnarySampleKit.patch)运行 `git apply --check` 和 `git apply`。仅新增本体、示例、目录及来源四个文件。

动机来自 R56 的七控制位测试。这里没有固定控制器、素数判别或图灵机的假设。应用于具体机器时，需另证观测等价于确定性一元轨道。带工作区的一般机器可能不具有这一性质。

STARDUSTLC666 · [Apache 2.0](../../LICENSE) · GPT-6 / Codex
