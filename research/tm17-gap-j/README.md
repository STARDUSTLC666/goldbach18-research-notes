# 17 态机 Gap-J 的局部周期和全带不重复

**即使只记录控制状态，最小最终周期也是 193,526 步。完整配置从未重复。** 这里给出一张从初态 0、全零纸带启动的 17 态二符号机。[总定理](src/GapJResult.lean) `TM17.Gap.J.observation` 同时证明永不停机、任意两个不同时刻的配置不同、局部观察的周期和标记增长的精确公式。所有时刻均按普通转移次数计算。

下载 [compare.html](compare.html) 用浏览器打开，可离线对比相隔一轮的两个时刻。选择起点并调节步数，橙色框对齐读头，绿色格表示 1。演示只运行前四轮。使用 Node.js 可以运行 `node test-demo.cjs` 复测 24 对时刻和四个预设按钮。

## 这张表

```text
1LD1RK_0LE0RB_0RA1LC_0LQ1RD_0LG---_1LM0RF_1LG0LH_1LH1LI_0RJ1RL_1RK1RJ_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LO0LP_0LC1LP_1RC1RO
```

A 至 Q 对应编号 0 至 16。每行依次给出读到 0、读到 1 的指令。`---` 表示停机。表格在 [GapJResult](src/GapJResult.lean) 中逐格写明，`agreement` 核对全部 34 格。

这是一张[双段编码](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/a28afb61bb0fdf23d818cda5a0ce1b83d33f757a/research/tm17-long/variants)的变表。按原标号把 J0 改为 1LD，从 J 出发，随后互换 A、J 的标签使新初态为 0。[Start17](src/Start17.lean) 对任意 17 态表及任意起态证明换名保持轨迹和停机时刻。以下都用读头为原点的相对坐标。

## 193,526 步内发生了什么

[GapJCore](src/GapJCore.lean) 证明 88 步启动到局部数对 (5,2)。[GapJRound](src/GapJRound.lean) 用任意有限左侧外部串 x，证明从 (5,2,x) 出发，42 段试除及回写共走 193,526 步，得到 (5,2,`stack 23 (stack 31 x)`)。其中 `stack p x` 在 x 前加 p+1 个 1 和一个 0，顺序由读头向左。两次保留旧左块的右侧拒绝分别发生在 (31,6) 和 (23,4)。

设 `T(n) = 88 + 193526 n`。每个 T(n) 都在同一个局部入口。[GapJCount](src/GapJCount.lean) 对每个 n 证明纸带有 **4 + 56n 个 1**，最左的 1 在 **−6 − 58n**。每轮增加一段 58 格的记录，其中有 56 个 1。

| 已完成轮数 | 转移次数 | 1 的个数 | 最左 1 的相对坐标 |
|---:|---:|---:|---:|
| 0 | 88 | 4 | −6 |
| 1 | 193,614 | 60 | −64 |
| 2 | 387,140 | 116 | −122 |
| 3 | 580,666 | 172 | −180 |

若在时刻 i < j 已有完整配置相等，由确定性，所有晚于 i 的配置都能向后平移 j−i 步而不变。将 T(i) 连续平移 193,526 次就得到 T(j)，但这两个入口的左侧记录不同，矛盾。[GapJCycle](src/GapJCycle.lean) 把这个论证用于任意时刻，包括每轮内部的所有步骤。

## 局部重复的严格范围

[Ray17](src/Ray17.lean) 定义 `Ray r x y`，要求状态相同，且所有整数位置 i ≥ −r 的纸带符号都相同。它包括读头右侧的整个无限半带。每一步只移动一格，因此经过 d 步，这种相同区域至多损失左端的 d 格。

[GapJWindow](src/GapJWindow.lean) 证明 T(n) 与 T(n+1) 的配置在 i ≥ −(7+58n) 上相同。由此对每个固定的自然数 r，取

```text
n₀ = ⌈(r + 193526 − 7) / 58⌉
```

对任意 t ≥ T(n₀)，时刻 t 和 t+193,526 的状态、以及 i ≥ −r 的全部符号都相同，但配置不同。只用到了单位移动速度和 T(n) 处的共同前段。这里的阈值是充分上界，未声称最优。

[GapJWeight](src/GapJWeight.lean) 证明每个足够晚的时刻都有精确增量。记 W(t) 为整条纸带上 1 的个数。取 r = 0，得到 n₀ = 3,337，于是

```text
t ≥ 645,796,350  ⟹  W(t + 193,526) = W(t) + 56
```

这个结论适用于每轮内部的每一步。比较相邻两轮时，两台机器在同一阶段读到相同符号、执行相同写入，所以整带标记数之差在这一阶段保持不变。一个周期过去，两次观察之间的 56 个 1 的净差完全落在观察区域以外。

## 为何 193,526 是最小最终周期

[GapJPeriod](src/GapJPeriod.lean) 的 `allPeriods` 与 `allRayPeriods` 给出完整判据。令 p 为任意自然数。只看控制状态，或同时观察状态和任意固定 r 对应的半带，足够晚以后每隔 p 步都相同，当且仅当 **193,526 整除 p**。

证明只需要每轮内四个位置的控制状态。下表中的偏移均从 T(n) 起算，对每个 n 同时成立。

| 步数偏移 | 0 | 2 | 7,862 | 104,625 |
|---|---:|---:|---:|---:|
| 状态编号 | 1 | 6 | 4 | 1 |

前两列排除周期 2。后两列相差 96,763，故也排除周期 96,763。第三列由偏移 7,733 处的 (20,2) 再走 129 步得到。这四个取样都在 Lean 里对任意轮数证明。

两个最终周期的最大公约数仍是最终周期，证明用带余除法。193,526 = 2 × 96,763，后者为素数。它的所有小于自身的正因子 1、2、96,763 都已排除，故其他最终周期必为它的倍数。这个论证也适用于每个保留控制状态的固定窗口。

## 与 17 态任务的关系

[官方题面](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search) 还需要反例存在时必停机。`scope` 证明对这张特定表，其满足正式规格当且仅当每个不小于 4 的偶数都有两素数分解。既然已证明机器永不停机，所缺的方向等价于完整的强哥德巴赫猜想。此处给出局部观察法的反例和可复用的引理，没有解决原题，也没有排除其他 17 态构造。

## 复核

使用 Lean 4.36.0、Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已有构建环境中将 Mathlib 和依赖的绝对路径放入 `LEAN_PATH`，在本目录运行以下命令。脚本在新临时目录中编译 [31 个模块](order.txt) 并逐个重放。[内核记录](logs/check.log) 包含各项公理依赖。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -B route.py | cmp - src/GapJRound.lean
python3 -B verify.py | diff -u logs/verify.log -
```

`route.py` 调用 `audit.py` 中的试除时钟生成证明源码。`verify.py` 逐格对照状态 0 版的表，在绝对坐标上独立重放四轮，检查 168 段的全部端点。程序复算没有作为 Lean 前提。原始试除构造出自 skayla2007 与 OpenAI Codex 的 Apache-2.0 提交。详见 [NOTICE](NOTICE) 及 [LICENSE](LICENSE)。
