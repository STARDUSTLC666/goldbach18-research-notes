# 17 态哥德巴赫行为挑战的阶段结果

**完整挑战仍然开放。** 这里给出三张 17 态表及 Lean 证明。三张表均从空白带启动，任意单位输入两步精确停机，任意双素数输入正确合并。每张表都有已经证明的普通移位反例。另有一套独立的升序试除证明，覆盖 WONDER662 在 [#14508](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/14508) 给出的三个核。

| 表 | 到 C(2,2) | 单位输入 | 双素数 | 包含普通移位的完整范围与失败点 |
|---|---:|---|---|---|
| Wheel 两种 | 17 步 | 全部 | 全部 | 两参数均在 2 至 24 时全对。C(25,2) 永远不到 C(24,3) |
| Boot12 | 12 步 | 全部 | 全部 | 左参数为任意偶合数时都回到起点。C(4,2) 永远不到 C(3,3) |

文中的目标为 [17 态行为挑战](https://www.goldbach.tech/?lang=zh#status?q=L-goldbach-tm-goldbach17-behavior-challenge)。入口格局 C(p,q) 从读头起写有两段 p+1、q+1 个 1，中间隔一个 0。H(n) 只在相对坐标 −1 和 1 至 n 为 1。普通移位要求从 C(p,q) 正步到达 C(p−1,q+1)，仅在双方都为素数时改为 C(p+q,2)。证明覆盖预置纸带，允许任意等待时间。

## 1　两张模 6 表的精确行为

[Wheel68.lean](src/Wheel68.lean) 定义 `TM17.Wheel.table v`。表的行从 A 到 Q，状态号 0 到 16，每行先读 0 后读 1，字母 L/R 表示移动方向。`---` 表示无下一步。空带从 A 开始，入口 I，停机 C。下表是 `v=false`。另一张表 `v=true` 只把 I0 从 1RF 改为 1RN。

```text
A 1LL 1LA    B 1LK 1RC    C --- 1RD    D 0RI 1RE
E 0RI 1RF    F 0RG 1RJ    G 0LH 0RH    H 1LA 1RH
I 1RF 0RB    J 0RI 1RN    K 0RI 1LK    L 0LK 0LM
M 1LB 1LM    N 0RG 1RO    O 0RI 1RP    P 0RG 1RQ
Q 0RG 1RF
```

令 W(n) 表示 n 为 2、3 或除以 6 余 1、5。读完前三个 1 后从 D 开始，先处理 2 和 3，再沿 F、J、N、O、P、Q 循环。读到分隔零时，D、E、J、O 放行，其余四个相位拒绝。所有素数均放行。2 至 24 内，放行条件恰与素性等价。

取 p,q≥2，令 S=p+q。下表给出到达时刻，未声称均为首次到达。

| 条件 | 目标 | 步数 | Lean 定理 |
|---|---|---:|---|
| W(p) 不成立 | C(p−1,q+1) | 2S+7 | `leftDrop` |
| 仅左项通过 | C(p−1,q+1) | 2S+9 | `rightDrop` |
| 两项均通过 | C(S,2) | 2S+13 | `promote` |

[Writeback68](src/Writeback68.lean) 证明任意外带上的具体扫描和写回步骤，[Moves68](src/Moves68.lean) 的 `positive` 汇总题面中满足的要求。[Unbounded68](src/Unbounded68.lean) 证明任意合法数对不能正步返回自身。假如存在周期，后继数对也会受同一周期约束，因而不能停机。每轮必须产生更大的和，但一个周期内读头和非零格的相对距离有上界，矛盾。

[Limit68](src/Limit68.lean) 的 `decline` 进一步证明，对所有 p,q≥2，能到达 C(p−1,q+1) 当且仅当至少一项未通过。若双项均通过，机器直接到达 C(S,2)。假设还会到达移位目标，从后者继续运行，或停在 H(S)，或较晚到达同一个 C(S,2)。前一种与总和至少为 S+2 的后续停机下界冲突，后一种造成周期。`maxWindow` 因而给出完整初始方窗的精确上限 24。由 C(25,2) 出发第 1779 步停在 H(29)，见 `wrongStop`。

[Schedule68](src/Schedule68.lean) 的 `scheduled` 证明空带在 `clock n` 步到 C(2n+2,2)。`forever` 与 `nonrepeating` 覆盖任意时刻的继续运行与配置不重复。**这不能推出强哥德巴赫猜想。** `wrongOnBlank` 给出空带第 1283 步的 C(25,3) 和第 1352 步的 C(28,2)，其间及以后都不会到 C(24,4)。`recurringErrors` 证明每个 p=30m+25 都会在真实空带轨迹上出现 C(p,3)，随后错误合并。

## 2　升序试除与精确出口

[Frames68](src/Frames68.lean) 保留 [WONDER662 的三张核表](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/14508)，在 17 态类型中用空行填充。这里的状态号在交换启动名称之前使用。输入 `start n l r` 让 C 读连续 n 个 1 的首格，左侧先有两个 0，右端有一个 0，再外面的 l、r 为任意有限布尔列表。以最初首格为坐标 0，n≥2。

* [Upward68](src/Upward68.lean) 的 `upwardClassify` 同时验证 Core12_Upward 的 V1 与 V2。素数时 D 在坐标 n 读 0，坐标 −1 至 n−1 为 1。
* [Built68](src/Built68.lean) 的 `builtClassify` 验证 Core13_Halt，允许任意控制器接口参数。素数时 D 在坐标 n 读 0，坐标 0 至 n−2 为 1。
* 三者在合数时都以 d=n.minFac 为首个命中除数，J 在 d−2 读 0，区间 −1 至 n−1 的其余各格为 1。三种结果的外侧串均保持不变。

[Sweep68](src/Sweep68.lean) 和 [Counter68](src/Counter68.lean) 给出计数器的精确往返操作。[Induction68](src/Induction68.lean) 的 `classify` 对剩余长度作强归纳，逐次递增候选除数，从余数判据推出首次命中。[Gates68](src/Gates68.lean) 把首次输入与上轮未命中的回接情况统一。

## 3　Core13_Halt 的直接应用 Boot12

[Zero68](src/Zero68.lean) 的 `TM17.Boot12.table` 已将启动状态换到 0，入口 N，停机 M。内部证明 [Twelve68](src/Twelve68.lean) 沿用原来的字母。换名后的公开表如下。

```text
A 0RN 0LC    B 0RL 0LB    C 1LE 1RM    D 1LJ 1LD
E 0LB 0LE    F 1RL 0LF    G 1RG 0RH    H 1RI 1RH
I 0LD 0LK    J 1LN 1RC    K 1LF 1LK    L 0RG 1LB
M --- 0RA    N 1RO 0RC    O 1LP 1LQ    P 1LI 1LP
Q 0RN 1LQ
```

两段均走素数出口后，末段再走 p+q+9 步即正确合并。若 p=2m+4，首次命中除数 2，J0 写 1 左移直接回到原配置。[Even68](src/Even68.lean) 先关闭所有外接转移，证明抵达 J0 之前不会再进入 N，继而排除任意晚的普通移位。[Period68](src/Period68.lean) 计数得到任意 q 上的最小正周期 4m²+26m+26。[Orbit68](src/Orbit68.lean) 使用第 32 步与第 58 步状态不同，确定真正的循环起点。空带第 33 步到 C(4,2)。对 i<j，两时刻配置相同当且仅当 i≥33 且 26 整除 j−i。换名后的定理依次见 `primePairs`、`evenCycle`、`first`、`equalTimes`。

## 4　独立复验

Lean 4.36.0，Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，Python 3.10 或更新版本。源码仅依赖 Mathlib 和本包。先在已构建的同版 Mathlib 工程中执行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"`，确保各项都是绝对路径，再进入本目录，使用相同版本的 lean 和 leanchecker。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -I -B audit.py | diff -u logs/audit.log -
```

[check.sh](check.sh) 在新的临时目录中按 [order.txt](order.txt) 单线程严格编译 19 个模块，再逐模块重放内核。源码不含预编译缓存。[运行日志](logs/check.log) 保留 64 次公理查询与逐模块重放结果。公理仅涉及 `propext`、`Classical.choice`、`Quot.sound` 的子集。[audit.py](audit.py) 另用绝对坐标和非零格集合检查有限样本，读取完成表的 Lean 行并比对转移。有限脚本只作交叉检查。

[Tape68](src/Tape68.lean) 改编自 STARDUSTLC666 的 FastCoreSkeleton，采用 Google DeepMind Cryptids 的机器语义。上游归属和改动见 [NOTICE](NOTICE) 与 [Apache 2.0](LICENSE)。研究与复核由 OpenAI Codex 辅助。
