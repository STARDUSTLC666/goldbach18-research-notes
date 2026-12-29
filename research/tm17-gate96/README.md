# Fold17 换轨后的六格约束

**保留两项局部功能，Fold17 的 P0、Q0、E0、E1、J0、J1 六格就必须全部有定义。** 即使允许这六格任意改写，交换 E、J 的名字后仍强制 `J0=0RJ`、`J1=1RE`、`E1=1RC`。E0 也不能取 `0RJ`。原表其余 28 格已经全部有定义，故这种改法无法空出真停机格。

证明见 [locked、lockedFinite](src/GateFold.lean)。两项测试都在同一张候选表上进行。证明没有固定从空带开始的任何写入或移动，也没有规定途中经过的状态序列。[官网 17 态全零带题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)现已由 dukedomlyx 与 OpenAI Codex 另用一张表解决。这是带条件的控制器约束。

## 两项局部功能

每组动作按读 0、读 1 排列，字母 A 至 Q 对应 0 至 16。三个字符分别为写入位、方向和目标状态。下列为 [原表](table.txt)。

~~~
1RK1RA_0LM0RB_1LB0RC_1RO1LO_1LP1RC_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RE_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LQ1RM_0LJ1LP_0LP1LQ
~~~

**接缝处能回到 P。** 在原点读 0，两边全为 1。从 P、Q 各自出发，都能经过正数步后到达状态 P。步数没有上界，两个起态各用自己的步数。最终读头位置和纸带内容都不限。此条件见 [ready](src/GateCut.lean)。

也可采用 [finiteTest](src/GateFinite.lean) 的有限版本。令原点为 0，左右各有连续 a、b 个 1，其余全为 0。对 P、Q 分别存在某组 a、b、n，在 n+1 步到达 P，且 n≤a、n≤b。这样最后一次读取也不会越过有限块的外端。a、b 和时间没有预设的统一数值。每个起态有一组见证就够了。局部性定理 [sameState](src/GateFinite.lean) 把有限测试转成上面的无限测试。

**存在一次向右启动 C 的过程。** 从状态 P 和某条纸带出发，经过任意 k≥0 步，读头右边紧邻两格恰为 1。接下来连续三步向右，依次写 0、1、1，第三步后状态是 C。任意中间状态均允许，读头的起止绝对坐标不限，三步以外的时间没有上界。当前格在第一步前读什么没有规定。精确定义见 [sweep](src/GateCut.lean)，三步解释见 [threeRight](src/GateRoute.lean)。

## 原表和绕行表

[original](src/GateFold.lean) 对 Fold17 取 a=b=3。[detours](src/GateRoute.lean) 把 E0 从 `1LP` 改为 `1RP`，取 a=b=5。两张表从接缝出发，最后都在原点左一格回到 P。下表列出执行的动作格。

| 测试 | Fold17 | 绕行表 |
|---|---|---|
| P 从接缝出发，填上中间的 0 | P0 J1 E0 | P0 J1 E0 P1 P1 |
| Q 从接缝出发，保留中间的 0 | Q0 | Q0 |
| P 从五个 1 左边的 0 出发 | P0 J0 J0 J1 E1 | P0 J0 J0 J1 E1 |

最后一行的初始 1 位于 1 至 5，k=2，五步后读头在 3，纸带原样。[exchange](src/GateRoute.lean) 进一步证明，只要在 E 读 0、右邻为 1，绕行表的三步与原表的一步到达完全相同的配置，包括相对读头的整条纸带。

## 为什么要用完六格

1. 允许的改动中，向右进入 C 且读写皆为 1 的动作只能来自 E 或 J。再往前追一步，倒数第二步也只能由 E 或 J 完成。这两步必由不同状态执行，记为 Z、T，于是 Z1 写 1 向右到 T，T1 写 1 向右到 C。
2. 三步中的第一步若来自 P0 或 Q0，接缝测试就会直接进入 Z、T，再由 C 不断向右。故它也来自 E 或 J 且读 0。
3. 假如 T0 空缺，或者它就是第一步的动作 `0RZ`，P0、Q0 就都不能指向 E 或 J。向右进入会落入 C 的无限右扫。向左进入时，Z1 或 T1 返回接缝。按先前写入的位，机器会停在 T0，或进入 C、B 的无限右扫。具体分支见 [leftT、leftZ](src/GateRay.lean)。
4. 此时 E、J 两态都没有来自外面的入口，和要求从 P 走到那三步矛盾。因此 T0 必须有另一条动作，第一步只能是 `Z0=0RZ`。[forced](src/GateCut.lean) 给出完整结论。

[finiteCut](src/GateFinite.lean) 还适用于更宽的表族。[Skeleton](src/GateRay.lean) 只要求 B1、C0、C1 与 Fold17 相同，所有进入 E 或 J 的动作来自所列六格，且所有 `读 1 写 1 右移到 C` 的动作来自 E 或 J。这时仍强制六格有定义，但其余格可空缺。若想规避此障碍，可改用进入 E 或 J 的其他通道、更换启动 C 的三步，或使接缝处理必须读到一段的外端。

## 复核

使用 Lean 4.36.0 和兼容的 Mathlib。将 Mathlib 及依赖的编译路径加入 LEAN_PATH，在本目录运行

~~~sh
set -euo pipefail
sha256sum -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
~~~

[检查脚本](check.sh) 在临时目录中严格编译六个模块并逐个用 leanchecker 重放。[内核日志](logs/check.log) 含主要定理的公理列表。独立模拟只检查表中三组有限例子。出处和改动见 [NOTICE](NOTICE)。
