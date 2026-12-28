# R68　两类状态压缩的界限

这两项结果分开回答不同问题。第一项允许重用同一状态，但保留指定的局部回写行为。第二项要求逐条指令相容。两者都没有限制全部 17 态或 18 态机器。

## 一个能完成全部数对更新的 18 态例子

在 [R44 的接线与三格条件](control.md) 下，只要求单位输入 `C(1,6)` 最终停在任意配置，仍至少需要 18 态。[`Route68.minimum`](new/Control68.lean) 只依赖 [31 格接线和三格回写](new/Route68.lean)，不要求空带启动或停机时间上界。若第 17 态以内完成回写，只剩两条路。一个在第 1、3 步重现完整配置，另一个在第 907 步后永远向右进入空白区。

[`Sharp68`](new/Sharp68.lean) 给出达到该弱条件下界的表。它同时满足全部数对更新，所有单位输入两步停机。停机带在相对位置 −2 多一个 1，因此违反精确输出。这里没有证明空带启动。

## 保留逐条指令时能合并多少状态

[`FoldLimit68`](new/FoldLimit68.lean) 证明，若保持每个原状态在两种读数下的写入、方向、停机性和后继的状态类，[R57 联合筛](../r57/boot.md)最少需要 18 态。[R56 奇偶筛](../r56/README.md)则恰可压到 14 态。允许改写动作时不能直接引用此下界。

[14 态表](Fold68.md)从全零带第 32 步到 `C(2,2)`，单位输入 6 步精确停机。对任意双素输入，合并时间是 `4(p+q)+20`。完整正确方框恰到 8。两数都通过「是 2 或为奇数」的筛选，且其中有合数时，永远到不了规定的下降目标。[失败域定理](new/FoldResult68.lean)包括空带上从未出现的输入。[空带轨迹](new/FoldOrbit68.lean)另证每个自然数 i 对应的时刻 `72i²+354i+376` 都会遇到错误输入 `C(9+6i,3)`。

## 复验

使用 [R56](../r56/README.md) 固定的 Lean 4.36.0 与 Mathlib 环境，设置绝对路径的 `LEAN_PATH`，在本目录运行。构建脚本复用至 R65 的上游依赖，不依赖 R66 或 R67 的计数结果。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
REPLAY=1 bash check.sh
python3 -B AuditControl68.py | diff -u logs/control.txt -
python3 -B AuditFold68.py | diff -u logs/fold.txt -
```

[模块顺序](new/order.txt)包含 R44 的四个源文件与本轮七个模块。见[严格编译记录](logs/compile.log)与[内核重放](logs/kernel.log)。Python 抽查用于交叉验证，全称结论来自 Lean。沿用 Google DeepMind Cryptids、F13BoundaryAndIso 及 R44、R56、R57 所列来源和许可，另参考 [Sesame7 的讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20763445)。研究与形式化由 OpenAI Codex 辅助。
