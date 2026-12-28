# Lift17 的空带启动、换行与第一处偏差

一张固定的 17 态二符号表从全零带 A 出发，第 510 步进入 (7,3)。以后左合数使左项减 1、右项加 1，两项同为素数使总和加 2 并从右项 3 重新开始。第三个分支有明确的缺口。**左素右合时总和加 1，提前离开了当前行。** 下文给出三支的通用公式、空带上的第一次偏差和一个约束后续改表的定理。

Lean 证明了这张表的实际空带轨道访问每个不小于 10 的偶数行，永不停机且从不重复相对配置。它可能跳过一行中剩下的候选，因此这些性质没有建立题目要求的哥德巴赫归约。原 17 态挑战仍然开放。

## 表与数对

[LiftTrial.lean](src/LiftTrial.lean) 的 `board` 从 A 到 Q 编号 0 到 16，每行依次给读 0 和读 1 的动作。E1 是唯一停机格。

```text
1RK1RA_0LE0RB_0RC1RQ_1LO1RD_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0LO1LD_0RD1RN_1RF0RL_0LG1RB_0RB0RN_0RC0LP_0LJ1LP_0LJ1RN
```

记 [m] 为 m 个连续的 1。状态 B 读取紧邻右侧的 0，图外全为 0。[LiftMove.lean](src/LiftMove.lean) 使用下列入口。

```text
11 0^(p−1) B0 [u] 0 [k] 0
```

左项为 p，右项 q = u+k+1。要求 p,q ≥ 3，u ≥ 1，k ≥ 0。空带启动的参数为 (p,u,k) = (7,2,0)。允许右串任意分段，方便用同一入口接回三种运算结果。每次试除从 n−1 开始递减，直到找到最大真因数 d(n) = n / minFac(n)。记 T(n) 为 `testTime n`，s = p+q。

| 当前条件 | 新参数 (p,u,k) | 新总和 | 精确步数 |
|---|---|---|---|
| p 合 | (p−1,u+1,k) | s | T(p)+2p+d(p)+10 |
| p、q 皆素 | (s−1,2,0) | s+2 | T(p)+q+3+T(q)+2s+16 |
| p 素 q 合 | (s−d(q),d(q)−1,1) | s+1 | T(p)+q+3+T(q)+2s+16 |

[LiftRun.lean](src/LiftRun.lean) 的 `Frame.transition` 和 `Frame.closed` 证明表中每个转移及下一个入口的合法性。[LiftMove.lean](src/LiftMove.lean) 的 `turn`、`again`、`reject` 和 `join` 包含任意有限外侧串参数，给出可以单独接用的局部引理。D 右扫，O 清除最后一个 1，P 回扫，J1 经 D 把读头送回分隔符。这个动作可连续作用于多个一元段。J0 最后经 O、C、Q 进入 N 和 B，擦除两段以重建试除入口。两侧共用试除过程和收尾操作。

## 无穷轨道与可核对的缺口

- [LiftLive.lean](src/LiftLive.lean) 的 `Frame.grow` 证明每次连续左合数分支都会因 p 严格下降而结束。接下来总和严格增加，且新 p 至少为新总和的一半。因此纸带在相对读头任意远的左侧都曾出现过标记。结合每步只移动一格和确定性，`noHalt`、`noRepeat` 分别排除停机和任意两时刻的相对配置重复。
- [LiftRows.lean](src/LiftRows.lean) 定义按上表取样的 `atIndex` 和实际步时 `clock`。总和每次增加 0、1 或 2。当总和为奇数且 p 是素数时，q 为大于 2 的偶数，只能增加 1。因此 `everyEven` 保证每个不小于 10 的偶数都至少出现一次。
- [LiftGap.lean](src/LiftGap.lean) 的 `firstGap` 以内核计算证明，在编号 0 至 111 的取样点上均未发生左素右合。编号 112 首次出现 (89,9)，右项的最大真因数是 3。下一点变为 (95,4)，总和 99。原本应在 98 这一行继续试 (88,10) 或跳过双偶数后试 (87,11)。这里的编号只指上表规定的取样序列。

## 误换行会连续发生任意多次

[LiftDesert.missedBlocks](src/LiftDesert.lean) 加强了第一处偏差的结论。任给长度 h 和下界 L，存在大于 L 的偶数 n，使 n、n+2、…、n+2(h−1) 每一行都满足以下条件。

* 在从全零带出发的实际取样轨迹中，没有一次在这一行的取样点读到两项均为素数。
* 这一行有一次左素右合转移，随后到达相邻的奇数行。定理同时给出转移前后两个普通步数在 `run` 中的等式。

这个结论描述 Lift17 如何离开各行。它没有判定任何一行是否存在哥德巴赫分解。

证明先用 [CapGap.bigGap](src/CapGap.lean) 取得两个素数 c、p，使 c 后至少 4h 个整数和 p 后至少 c+4h 个整数都是合数，并使 p 足够大。考虑 2h 个偶数 p+c+2 至 p+c+4h。若某一行出现双素数出口，下一行的左项至少为 p。`floorStep` 证明此后左项永不降到 p 以下，因为只有左合数才使左项减少，而 p 为素数。

于是之后若本段中另一行也出现双素数出口，其左项必须等于 p，右项则在 c+2 至 c+4h 之间，矛盾。因此整段至多一行有双素数出口，前后两半至少有一半全部漏检。两处素数空隙的存在用到 Mathlib 的狄利克雷等差数列素数定理。

## 改表所需改变的最早轨迹

[LiftRigid.lean](src/LiftRigid.lean) 的 `rigid` 对任意另一张同编号 17 态表 M 成立。若从全零带 A 出发，M 与 Lift17 在 t = 0 至 119 每一个整数时刻的状态和相对纸带都相同，则以后所有时刻也相同。

证明对每条已定义指令给出一个出现时刻和一个相对坐标，后者可以区分向左与向右移动。下一状态和写入位再由相邻两配置确定。至第 119 步时，全部 33 条已定义指令都已经出现。E1 从不执行。[LiftSharp.lean](src/LiftSharp.lean) 的 `sharp` 证明把 M1 改为停机可以保持第 0 至 118 步的全部配置，第 119 步开始分歧，因此上界精确。

这个结论允许后续搜索改动启动过程后再汇合到同一个数对。它只排除保持整段前缀不动的补丁。

## 本地复核

请确保已构建 Mathlib 的 `Mathlib.NumberTheory.LSeries.PrimesInAP` 模块。

采用 Lean 4.36.0，Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，Python 3.10 或更高。先在已构建的同版 Mathlib 工程中执行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"` 并确保路径为绝对路径，再进入本目录。

```bash
set -euo pipefail
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

[check.sh](check.sh) 在临时目录按 [order.txt](order.txt) 单线程严格编译全部 11 个模块，逐模块运行 leanchecker。记录见 [logs/check.log](logs/check.log)。[audit.py](audit.py) 用绝对坐标模拟空带启动、650 组输入及 (89,9) 的完整一步转移，另以算术递推统计取样时刻，并从空带逐步模拟至第 13,235,811 步，比对 121 个取样点。有限复核记录见 [logs/audit.log](logs/audit.log)。所有 Lean 证明都独立于 Python 运行结果。署名和许可见 [NOTICE](NOTICE) 及 [LICENSE](LICENSE)。
