# Fold17 · 全零带上绝对配置的重复判据

> **从状态 0、原点、全零双向纸带启动，任意两个不同时刻的完整配置都不同，当且仅当每个不小于 4 的偶数都是两个素数之和。** 完整配置包括状态、读头的绝对整数坐标和每一格的符号。该结论没有判定强哥德巴赫猜想的真假。

[Lean 总定理](src/FoldPublic.lean) · [绝对坐标模型](src/FoldAbsolute.lean) · [固定转移表](table.txt) · [内核记录](logs/check.log) · [署名与许可](NOTICE)

## 如何读这张表

A 至 Q 对应 0 至 16，每行依次给出读 0 和读 1 的动作。例如 `0LM` 表示写 0、向左移动一格、进入 M。每一步改写当前格并移动一格。34 项全部有定义。这张表对所有输入都不停机，无法用它直接交[官网 17 态空带停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)。

把运行 i 步后的绝对配置记为 X(i)。[challenge](src/FoldPublic.lean) 同时证明了下列结论。

* 存在 i<j 且 X(i)=X(j)，当且仅当存在偶数反例。
* 有这样的 i、j 时，X(i)=X(i+2)，X(i)≠X(i+1)，且 j−i 是偶数。最小反例 n 满足 4≤n≤i+1。
* 当机器在 B 态读到 0、左邻格是 1 时，[readout](src/FoldPublic.lean) 证明，读头严格右侧的前 n−1 格是 1，之后全为 0。连续 1 的个数加 1 就是最小反例。[readLeast](src/FoldAbsolute.lean) 给出反向可达性。

## 为什么必须检查绝对位置

一台始终在空带上右移且保持状态的机器，每步的相对配置相同，绝对位置却逐步增加。对 Fold17，先用[相对配置分类](src/FoldCycle.lean)证明任意一次重复都落在 B、M 两态之间，再证明两个动作的位移恰好抵消。由此对这台机器的每一对时刻都有

~~~lean
theorem compare (i j : ℕ) : X i=X j ↔ trace i=trace j
~~~

证明见 [FoldAbsolute.lean](src/FoldAbsolute.lean)。其中 `X` 由原点的全零带逐步生成，`trace` 按读头相对坐标计算。没有预设“不发生平移”，也没有把有限运行记录外推。

## 来源和复核

[Fold17](src/Fold17.lean) 在 skayla2007 与 OpenAI Codex 的[已验收 18 态停机表](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/72da4dbca55f66fa6244700cfb5bf848726a9e13)上合并 E、M，保留 M 读 1 的动作。循环判据已有[18 态空带循环构造](https://github.com/skayla2007/goldbach-18-blank-cycle/blob/main/README.zh-CN.md)。本包沿用 [R75](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/6168023259084d50d001f8f7b4205d28828701ca/research/tm17-fold) 的 17 态表与相对坐标定理。新增绝对坐标判据及读数证明。没有主张 17 态为最小状态数。

使用 Lean 4.36.0、配套 Mathlib，设置包含依赖的绝对 `LEAN_PATH` 后，在本目录运行

~~~sh
sha256sum --quiet -c SHA256SUMS
bash check.sh
~~~

脚本在空目录按[依赖顺序](order.txt)严格编译并逐个运行 `leanchecker`。
