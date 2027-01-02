# R104 · Quick16 的前 186 步排除了哪类真停机改造？

**如果每个 Quick16 状态在候选机上始终对应同一个状态，并且前 186 步移动方向一致，那么候选机从这些状态中的任何一个出发，在任意纸带上都永远不会真停机。** 初态纸带可以任意选，读入、写入的符号可以改变，甚至可以给候选机任意多个额外状态。这个条件足以封闭一个 16 态子机。

这是对 [NidoSen 的 Quick16](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415) 的条件性限制。若要借助 Quick16 实现可达的缺指令停机，可以尝试在前 186 步内改变运动轨迹、把同一状态的不同访问拆开，或者改变模拟的步长。本结果没有排除任意 16 态方案。下文的两张无限同步表运行时均不会真停机，均不能据此交卷。哥德巴赫猜想仍未由本结果证明。

## 观察哪些量

使用单带、双向无限、二符号确定机，缺指令表示停机。用 A 至 P 表示状态 0 至 15。以原表从全零带、状态 A、坐标 0 出发的运行作为参考。固定映射 `f` 从这 16 个状态到任意候选状态集，可以尝试合并状态。

[Track](src/MapTrack.lean) 要求候选机在时刻 0 到 k 的状态为参考状态的 f 像，在第 0 到 k−1 步方向与参考一致。即 k 个方向和 k+1 个状态，时间从零计数。初始纸带仅在具体标明时要求全零。每步照常写入当前格，其余格不变。固定前缀的数据只用到 k=192，[locations](src/MapTrack.lean)、[ok192 和 sameTable](src/MapExamples.lean) 用 Lean 内核核对它们与真实轨迹的关系。无限时间结论改用 [physicalStep](src/MapForever.lean) 直接迭代机表。

| 假设 | Lean 结论 |
|---|---|
| 任意起始带，186 步 | [rigidity、bound](src/MapTrack.lean) 证明 f 必为单射，像中每态的两条指令都有定义，后继仍在像中。任取该 16 态中的一个和任意新纸带都不可能在任何有限时刻停机，见 [never](src/MapForever.lean)。 |
| 16 态且至少缺一条指令 | [sharp](src/MapExamples.lean) 证明可匹配的最长前缀正好是 185 步。删除 N0 即可从空带达到这个长度。 |
| 全零带，191 步 | 固定状态名时恰有四张表。见 [all191、unique](src/MapExamples.lean)。 |
| 全零带，192 步 | 固定状态名时恰有两张表。见 [all192](src/MapExamples.lean)。允许额外状态时分类只约束 f 像中的指令，见 [two](src/MapTrack.lean)。 |
| 全零带，192 步之后 | [forever](src/MapForever.lean) 证明每一时刻的控制状态和移动方向继续同步。每次到达 M 时连整条纸带都相同。 |

这与只固定写入和方向、允许状态历史任意变化的限制有不同的前提。这里不要求候选机与参考机写入相同符号。

## 证明与新表

1. [MapWalk](src/MapWalk.lean) 给每次写入和每个首次读取的格子分配未知位。重复经过同一坐标时，读取值等于上次写入值。若两次访问同一状态时移动方向、后继或写入有一项不同，读入的位必相反。反过来，状态和读入都相同会强制写入和后继相同。
2. [cert.py](cert.py) 根据这些约束逐个排除 120 对状态合并。它输出 [普通 Lean 证明](src/MapProof.lean)，无需信任外部求解器。[MapRank](src/MapRank.lean) 继续证明全部 32 个输入槽都被迫使用。
3. [MapGauge](src/MapGauge.lean) 和 [MapTree](src/MapTree.lean) 用每个状态的读列是否对调、每条指令的写位是否取反来描述差异。48 个变量之间的 45 条连边把自由度压到最多三位。空带首读固定一位。时刻 187 在坐标 +1 写下的符号又会在 191 被 G 读取，这决定了 N0 的写位。另两张改变 N0 的表可以维持 191 步，下一步后控制状态就不同。
4. 余下一位给出与原表不同的同步表。将 B 和 L 的读入列分别互换，再翻转 G0、H0、H1 的写位，得到下表。

```text
1LF1LG_1RB0RK_0LA1RC_0RC1LO_0LJ0RO_1RF1LM_1LH0LG_0LI0LH_0RB0RL_0RJ0RO_0RN0RD_1RL0RF_0RC1LG_1RN1RC_1LP1RO_0LE0LM
```

[MapTwin](src/MapTwin.lean) 的归纳不变量允许右侧一段临时内容在两台机上分别是 `1^k 0` 和 `0^k 1`。向左移动的 H 扩展这段区域，返回时 B 或 L 一格一格地恢复共同内容。[MapEqual](src/MapEqual.lean) 证明两机全程同步，报告时刻完全一致。

[MapSignal](src/MapSignal.lean) 把反例判据推广到每一台通过 192 步空带测试的候选机。到达 f(M) 且当前格和右邻格都是零的事件存在，当且仅当存在偶数哥德巴赫反例。对每个 n ≥ 4，n 是反例当且仅当恰有一个时刻到达 f(M) 且仅相对坐标 2 到 n−1 为 1。每次这样的报告还满足 `(n+1)^2+301 ≤ 2t` 以及 `n ≤ 2t+4`。这是一种外部读数。

## 复核

使用 Lean 4.36.0、匹配的 Mathlib 和 Python 3，确保 PATH 可找到 lean 和 leanchecker，LEAN_PATH 可导入 Mathlib。在本目录执行以下命令。也可以在已有 Mathlib 工程下用 `lake env bash /本目录的绝对路径/check.sh`。

```sh
sha256sum -c SHA256SUMS
python3 -B audit.py
bash check.sh
```

[check.sh](check.sh) 在临时目录重新生成证明并逐字节比较，按 [order.txt](order.txt) 重编并逐个重放。附上 [12 个新模块各自的编译和内核重放记录](logs/new.log) 和 [未改动的 10 个依赖的 R102 记录](logs/r102.log)。本次逐模块编译复用了 R102 的依赖构建。来源和许可见 [NOTICE](NOTICE)。

[独立模拟](audit.py) 对照原表与 Lean 定义，复查六组打包常数、删 N0 的停机时刻、另外两表的首次分歧以及新表前 200000 步，含 4987 次 M 状态全带比较。[输出](logs/audit.log) 首四行依次为原表、新表、两者各自翻转 N0 写位的表。有限模拟只用于复核。
