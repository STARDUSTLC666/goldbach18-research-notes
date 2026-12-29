# Pulse17 · 减少预写带上的标记

从状态 0 出发，给定下文的一条固定、可计算的双向纸带，17 态二符号程序停机当且仅当存在哥德巴赫偶数反例。若执行 t 步后停机，则有反例 m 满足 4≤m≤2t+4。[Pulse.specification](src/PulseTape.lean) 和 `oneTape` 给出 Lean 证明。

**[官网任务](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)要求全零带，仍然未解。** 这张表从全零带的状态 0 出发，两步后恢复初态，永不停机。证明见 `blankPair` 和 `blankNever`。本文没有证明在全零带上也有上述等价性。

## 物理转移表与初始纸带

A 至 Q 对应 0 至 16。每组先读 0 再读 1，指令依次为写入值、方向、下一状态。C 读 0 是唯一的停机格。

```text
0LM1RA_1RB1RK_---0LJ_0RQ1RE_0RO1RE_1RF1LM_1LH0LG_0LH0LI_0RB1RL_0RI1LJ_0RN1RD_0RL0RF_0RA1LG_1RN1RA_0LO1LP_1LC1LP_1LA1RL
```

读头从坐标 0 开始。i≤6 时只在 −4、−2、−1、1、2、3、4 写 1。从坐标 7 起由下表决定。先取 n=6，每轮将区段写在 n+1 开始的位置，然后更新 n。表中 q 是到达新行后先试的右项，第 6 行先试 (3,3)。

| 按顺序适用的条件 | 区段 | 新行 | q |
| --- | --- | --- | --- |
| n+1 是素数 | `0100` | n+4 | 4 |
| n+1 不是素数，n+3 是素数且 f(n+4) 为真 | `1100` | n+4 | 3 |
| 其余情形 | `00` | n+2 | 3 |

取 [`f = Plan.marked`](src/BeaconCoverage.lean)。对 n 的每个素数分拆 u+v=n，都要求 u−2、v−2 中至少一个是素数。这个判据用有界枚举计算，无分拆时也返回真。可计算性本身并不提供 17 个状态内生成整条输入的程序。

## 如何保留停机条件

* [BeaconPulse](src/BeaconPulse.lean) 证明第一种区段可少写一个 1。若 n+1 为素数，程序用 13 步恢复探测所需的图样，接着转入 (n,4)。略过的分拆可以交换两项。对任意偶数 N≥8，从 (N−4,4) 开始检查仍能找到任意已有分拆的某个排列。
* [FixedFrame](src/FixedFrame.lean) 证明有限带执行若首尾总宽度不变，则执行时不会触及外部，可分别指定两侧的缺省值。[PulsePlan](src/PulsePlan.lean) 以此把有限运行接到无限纸带上。证明先用 R81 逻辑字母，再由 [PulseTape](src/PulseTape.lean) 整体取反，给出上面的物理表与空白左端。
* 对任意策略 f，`sameSearch` 说明是否停机与 R81 同策略一致。行与行之间可能跳过一个偶数。`Plan.covered` 证明用 `marked` 时，任何反例 m 要么在所选行中，要么 m+2 也是反例且在所选行中。无需假定有反例，也无需保证停在最小反例上。`timed` 对每个实际停机时刻给出界限。

## 可以省多少个 1

对每个偶数 m≥6，考察相邻两格 (m−1,m)。令 S 是所有 6≤m≤x 中未被排入行序列的偶数。S 取决于策略 f，与机器是否已经停机无关。[PulseBits](src/PulseBits.lean) 证明下列结论。

* `pairCells` 与 `exactSets` 给出具体位置。被选中的行对应 `00`。未被选中的行中，m−1 为素数时对应 `01`，其余对应 `11`。这些完整格对中的 1 恰有 |S| 加上 S 中 m−1 非素的项数。
* `saving` 证明每个 x≥8 的计数都严格小于 R81 同策略在取反编码下的 2|S|。`singles` 证明 f 恒假时计数恰为 |S|。这个更省的策略仅获得 `Plan.pureIff` 的受限反例条件，无法直接替代 `marked` 的结论。
* `zeroDensity`、`unbounded` 和 `aperiodic` 证明这些 1 的个数除以 x+1 趋向 0，但任意远处仍有 1，右尾不会最终周期化。上述结论限于本文的编码族。

## 复核

用 Lean 4.36.0 与对应 Mathlib，在已构建的 Mathlib 项目中取得依赖的绝对路径并设好 `LEAN_PATH`，再进入本目录运行下列命令。

```sh
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py 100 | diff -u logs/audit.log -
```

[重放记录](logs/check.log) 覆盖 [24 个模块](order.txt)。[独立模拟](audit.py) 对三种策略逐步执行转移并核对行入口纸带。在 `marked` 样例中，第 7 至 100 格的 1 由 40 个降至 28 个，14,534,538 步到达第 100 行。此处仅作有限复核，参见[运行记录](logs/audit.log)。来源及许可见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
