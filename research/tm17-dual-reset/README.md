# Dual17 两个自由格的停机分类与任意跳行障碍

从第 12 行首个双素数出口 (7,5) 出发，**无论 J0、Q0 怎样填写，都到不了第 14 行或之后任何偶数行的合法入口**。允许在两个自由格之间反复切换，允许跳过任意多行，运行时间没有上限。主定理是 [DualBarrier.noLaterEntry](src/DualBarrier.lean) 中的 `TM17.Dual.Reset.noLaterEntry`。

这一结论适用于 [Dual17](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/3c3f2db92c330be84181196aefff211c35bb415d/research/tm17-dual) 的固定 32 格和指定的入口、出口规则。这里从成功信号出发。未证明每种表都能从空带到达这个信号，尚未解决[官方 17 态空带停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)。

## 精确分类

[离线查询页](Dual17.html)可点选两个动作。每个格子有 68 个写入、移动、转移组合以及未定义停机一种选择。状态 A 至 Q 排列，每组先读 0 再读 1。

```text
1RK1RA_0LE0RB_1LB0RC_0RO1LP_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_???1RQ_1RD1RN_1RF0RL_0LG1RB_0RB0RN_0RJ1RM_0LD1LP_???1RC
```

记 [k] 为连续 k 个 1，状态字母写在所读格前，外部全零。

```text
pair' p q    11 0^(p−1) B0 [q+1]
signal p q   [p+1] 0 [q+1] 00 J0
```

从 `signal 7 5` 计时。步数是遇到未定义指令前已完成的转移次数。若 J0 没有定义，计为 0 步。

| 经验证的行为 | 组合数 |
|---|---:|
| 20,000 步以内停机 | 1,669 |
| 更晚停机 | 6 |
| 所有时刻都有下一步 | 3,086 |
| 合计 | 4,761 |

[DualTotal](src/DualTotal.lean) 的 `verdict` 合并两格的穷举及未读 Q0 的通用分支。[DualBarrier](src/DualBarrier.lean) 的 `exactClock` 给出停机时间的双向等价，`endless` 证明其余情形一直运行。[DualStats](src/DualStats.lean) 的两向编号、`totals` 和 `delays` 核验总数及迟停清单。

| J0 | Q0 | 步数 |
|---|---|---:|
| 0RQ | 0RG | 170,522 |
| 0RQ | 1LL | 38,774 |
| 1LO | 0RF | 38,774 |
| 1LP | 0RF | 38,786 |
| 1RP | 0RF | 38,798 |
| 1RQ | 0RF | 38,762 |

[最晚的一例](src/DualLate.lean)在第 816、2,762、6,266、11,760 步陆续回到 J0。右侧的 1 块依次从 6 增至 12、18、24、30。下一轮试除遇到 35 的因子 5，原先的增长规律中断。上轮 20,000 步内的 3,092 个未定分支至此全部分类。

## 如何排除所有后续偶数行

合法入口沿用 [Rows.Row](src/Row17.lean)。它是 `pair' p q`，其中 p ≥ 1、q ≥ 2、p+q 等于行号，且所有右项小于 q 的候选都已知失败。允许从一行中途开始。

1. **利用局部纸带排除大左项。** [DualGuard](src/DualGuard.lean) 从读头左边越过两个 0 和第一段 1，在分隔符后检查第二段 1 是否至少长 9。`signal p q` 在 p ≥ 8、q ≥ 2 时一定满足这个特征。每段证书覆盖起点到终点之前的所有配置，停机时还检查终点。因此任意时刻都不可能出现这种信号。
2. **若后来一行有分解。** 单行定理迫使合法入口到达右项最小的成功对。这个数对的左项至少与右项一样大。总和至少 14 时，左项小于 8 只可能是 (7,7)，但第 14 行的 (11,3) 更早。于是出现第一步已排除的信号。
3. **若后来一行没有分解。** 扫描将停在 [DualLine.terminal](src/DualLine.lean)，其右方从第 2 格到第 s+1 格都是 1，s 是行号。每个实际停机分支都附带了读头右方第 100 格为 0 的证明。确定性迫使 s < 99。[DualBlock.smallRows](src/DualBlock.lean) 用有限素数见证覆盖 14 至 98 的 43 个偶数，得出矛盾。这里没有使用强哥德巴赫猜想。

由 `earliestTwelve` 和 `noFourteenEntry`，从不超过 12 的基数起逐行复位的 `Rows.Reset` 也不可能成立。若另有一种构造绕过第 12 行的指定出口，或采用不同的行内顺序、转移和带编码，本结论不直接约束它。

## 无限轨迹怎样核查

* 1,788 种用 [DualLoop.pump](src/DualLoop.lean) 证明。有限窗口再次出现时，其外的左侧内容可以任意变化。
* 1,289 种先回到试除计数器。[DualGrow](src/DualGrow.lean) 在每次降低试除上限时核对余数，证明近端数字块可以一直增长。[DualExtend](src/DualExtend.lean) 另有 7 种不经过试除计数器就能增长的情形。
* 2 种填法走交替的 10 串。[DualZig](src/DualZig.lean) 对向左及向右的扫描分别归纳。
* 上述分组按证书整理。[DualPath.forever](src/DualPath.lean) 对任意观察时刻作强归纳，每段回返都用掉正数步。没有假设完整纸带会重复。

## 复核

Lean 4.36.0 与 Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。将已构建 Mathlib 及依赖的绝对路径放入 `LEAN_PATH` 后，在此目录运行以下命令。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

检查脚本在新目录编译 [44 个模块](order.txt)并逐一交给 `leanchecker` 重放。默认串行，可设置 `CHECK_JOBS=2` 并行处理互不依赖的模块。[核验记录](logs/check.log)按模块顺序汇总同一轮各批次的检查。附带的[绝对坐标模拟器](audit.py)独立复现所有停机时间，并对其余组合逐一运行 20,000 步。无限性依赖 Lean 证明。

原型由 skayla2007 与 OpenAI Codex 提交。改动及许可详见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
