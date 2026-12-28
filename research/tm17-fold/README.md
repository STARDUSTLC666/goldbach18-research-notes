# Fold17 · 空带上的二步循环与前 1,541 步的唯一性

这台 17 态二符号机从状态 0 的全零纸带出发。**完整配置出现重复，当且仅当存在强哥德巴赫反例。** 任何重复都来自同一个二步循环，循环中的纸带给出最小反例。见 [总定理](src/FoldResult.lean) 和 [重复的完整分类](src/FoldCycle.lean)。

[官网 17 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)要求遇到未定义指令停机。Fold17 的 34 格全部有定义，永远不停机。`exactScope` 证明这张表满足官网停机规约当且仅当强哥德巴赫猜想成立。**本研究没有解出该题，也没有证明猜想。** 下文的状态下界仅针对指定的动作记录。

## 转移表与输入

```text
1RK1RA_0LM0RB_1LB0RC_1RO1LO_1LP1RC_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RE_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LQ1RM_0LJ1LP_0LP1LQ
```

A 至 Q 对应 0 至 16，每行按读 0、读 1 排列。例如 `0LM` 表示写 0、左移、转到 M。完整定义见 [Fold17](src/Fold17.lean)。改编自 skayla2007 与 OpenAI Codex 的[已验收构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/72da4dbca55f66fa6244700cfb5bf848726a9e13)。循环报告反例的思路已有[前作](https://github.com/skayla2007/goldbach-18-blank-cycle)。署名、许可和改动详见 [NOTICE](NOTICE)。

把原表的 E 和 M 合为 M，把原 R 改名为 E。原 E0 与 M0 相同，原 E1 停机，原 M1 执行 `1RB`。合并后保留 M1。[逐步投影](src/Fold17.lean)证明，原机上每段成功执行的计算都能投影到这张表，读头动作、写入和步数不变。

## 如何判断循环

配置是状态加上以读头为原点的整条双向纸带。数对 (p,q) 的状态为 B，格 −p−1、−p 和 1 到 q 为 1，其余为 0。偶数 n 的标准入口为 (n−3,3)。

1. [逐行证明](src/FoldRows.lean)从第 58 步的 (3,3) 开始。若之前的偶数均有分解，机器就到达第 n 行。若 n 是最小反例，扫描最终到达 (1,n−1)。
2. 此时 B 读到 0、左邻为 1。B0 执行 `0LM`，M1 执行 `1RB`。两个符号原样写回，读头走回原位，状态在 B 和 M 之间交替。`exactSignal` 证明从空带运行时，这个局部信号只会在最小反例的末端出现。
3. [反向证明](src/FoldCells.lean)排除所有其他原因造成的重复。若 i < j 时配置相同，之后每个配置都可在 j 步以前找到。读头每步只走一格，从空带出发，任何时刻带上的 1 都必须在相对区间 (−j,j) 内。若每个偶数都有分解，机器将进入第 2j+6 行，其中的左标记越过该区间，矛盾。
4. [`classify` 和 `timed`](src/FoldCycle.lean)进一步证明，i < j 时两配置相等，当且仅当 j−i 为偶数且第 i 步已处在最小反例对应的两个配置之一。最小反例 n 满足 n ≤ i+1。在 B 的那个配置，读头右侧连续 1 的个数加一就是 n。

[`nonrepeatIff`](src/FoldResult.lean)把这台机器的全时刻不重复与猜想写成等价式。要转回[正式题面](src/Target17.lean)，`replacement` 给出一条充分条件。一张候选表若在每次 Fold17 信号出现时最终都会停机，且每次自身在 t 步停机都能推出 Fold17 在某个 i ≤ 2t+3 时出现信号，就符合题面。候选表可以改变轨迹。

## 为什么无法原样保留开头再改成停机

[`rigidity`](src/Rigid17.lean)的输入只有从空带开始前 1,541 步的写入位和移动方向，时刻从 0 到 1,540。允许改变起态，允许重新命名状态。观察者看不到控制状态，也不另给读取位。

| 对指定记录的要求 | Lean 结论 |
|---|---|
| 完整重放这些写入和移动 | 至少需要 17 态 |
| 恰用 17 态重放 | 起态及全部 34 格都由表的状态改名给出 |
| 重放且至少有一个未定义格，即使该格不可达 | 至少需要 18 态 |
| 至多 17 态，有未定义格，又符合官网规约 | [必须在这段记录内改变至少一次写入或移动](src/FoldFront.lean) |
| 初态 0，仅删掉 Fold17 的任意非空一组指令 | [最多执行 1,024 步即停机](src/Prune17.lean)，只删 D1 恰好执行 1,024 步 |

[Recording](src/Recording.lean)用空带和每次写入、移动恢复读入位。[LearnRules](src/LearnRules.lean)选出 17 个时刻。任取两者，沿相同的读入序列前进，最多看 6 步就会遇到不同的输出。因此它们必须使用不同的状态。在 17 态下，这些时刻已经用尽全部状态。[LearnProof](src/LearnProof.lean)用确定性和逐项排除恢复其余必要的状态相等式，最后核对所有转移和起态。

上表最后两项使用了[独立的小区间证明](src/FoldInterval.lean)。所有小于 8,192 的偶数从 4 起都有分解，正式题面的 n ≤ 2t+4 因此保证 t ≥ 4,094。这排除了提前停机来逃避观察。1,541 是本证明的充分长度，尚未断言它最短。对从一开始就改变动作的其他 17 态表没有给出一般排除。

## 第 98 行和独立复算

[`row98`](src/FoldFront.lean)证明空带轨迹按以下顺序到达各配置。[`recordedHorizon`](src/FoldInterval.lean)还无条件证明能到达第 8,192 行的入口。下表的具体步数由[绝对坐标模拟器](audit.py)算出，只有到达次序和第 58 步的启动时间在此用 Lean 证明。

| 已执行步数 | 绝对读头位置 | 数对 |
|---:|---:|---|
| 58 | 4 | (3,3) |
| 9,779,286 | 96 | (95,3) |
| 11,098,090 | 90 | (89,9) |
| 12,157,870 | 84 | (83,15) |
| 12,736,318 | 80 | (79,19) |
| 13,027,450 | 98 | (97,3) |

## 复验

Lean 4.36.0，Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。将已构建的 Mathlib 和依赖的绝对库路径放入 `LEAN_PATH` 后，在本目录运行以下命令。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -B emit.py | cmp - src/FoldData.lean
python3 -B emitProof.py | cmp - src/LearnProof.lean
python3 -B audit.py | diff -u logs/audit.log -
```

脚本在新建目录中编译并逐个重放 [22 个模块](order.txt)。[内核日志](logs/check.log)列出定理公理依赖。[模拟日志](logs/audit.log)另行记录首次访问和具体步数。Python 用于生成证明源码及交叉检查，Lean 的证明无需信任模拟结果。源码按 [Apache-2.0](LICENSE) 提供。[官方讨论 #15484](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484)。
