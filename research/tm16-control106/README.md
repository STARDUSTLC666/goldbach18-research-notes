# R106 · 只记录控制状态，空带推迟停机的极限是 15 步

取 [Pair16](table0.txt) 从 A 和两个标记 {7,9} 出发的完整试验。删除所有读写位、方向、读头位置，只留下 [1,434 个状态](states.txt) 以及最后确实遇到缺项这一事实。另取一张能复现实验的 16 态表，**复现时允许任选初始纸带，甚至允许无限多个 1**。把这张表放回全零带，从任意状态出发。

**若这次空带运行停机，必在第 0 至 15 步之间停机。15 可以达到。** [上界](src/Limit106.lean) 和 [下界实例](src/Peak106.lean) 合在 [sharpBound](src/Site106.lean)。复现实验和空带运行是两次独立启动，使用同一张表。

[16 态空带题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)并未要求这串状态。这里给出的限制只对保留这串状态的方案生效，官网任务仍然开放。项目最初研究 18 态，17 态已有 dukedomlyx 与 OpenAI Codex 的证明。

## 证据与范围

| 复现试验时给定的条件 | 可证明的结论 | Lean 入口 |
|---|---|---|
| 初始纸带完全自由 | 从任何空带起点真停机至多 15 步，存在从 A 恰走 15 步的例子 | [sharpBound](src/Site106.lean) |
| 初始带上至多 455 个 1 | 只有 8 张表。镜像、整体位极性、临时字段编码各有两种选择。换到空带后只能立即停或永不停 | [classify、unique、examples](src/Examples106.lean)，[blank、immediate](src/Blank106.lean) |
| 允许 456 个 1 | 有完全相同的状态串，读头却走出另一条路线。非标准运动的标记数下界恰为 456 | [cost](src/Sweep106.lean)，[sharp](src/Sharp106.lean) |
| 仅坐标 7 和 9 为 1 | 恰好两张表。它们对任意 n ≥ 4 的双标记输入同时给出相同结果 | [two](src/Examples106.lean)，[terminal、oneRow](src/Rows106.lean) |
| 另一个问题，比较 Quick16、R97、O→N 与 R105 九张表 | 即使允许任意重命名，到九张表集合的最小改表数仍恰为 4 | [Gap.sharp](src/Distance106.lean) |

### 观测中没有藏入读写位

用 A 至 P 表示 0 至 15，右移为正，起点坐标为 0。读头在时刻 0 位于 A，时刻 1,433 位于 N。在 [Control](src/Control106.lean) 中，前 1,433 步必须有定义、下一状态必须是指定的下一个字母，最后一条指令必须缺失。状态名固定。若换名，必须对整个试验使用同一个置换。逐次拆分同一个字母、只匹配若干片段、最后仍可继续，均超出本定理。

[Schedule106](src/Schedule106.lean) 为方便证明把每个时刻存成五位。高四位是状态，低位给参考表的两条出边编号。每个状态的两个目标不同，缺项也算一个目标，两条边都用到过。可以从相邻状态和最后的停机事实恢复边号。候选机究竟读 0 还是 1 是未知量。由 [Control.forced](src/Control106.lean) 推出，候选机在每个状态只能一致地保留或交换两个列号。审计脚本另用字符版状态串核对打包数据。

## 为什么有统一的 15 步上界

1. **先确定方向的可能性。** 如果一段运动首次回到旧位置，这次读到的就是离开时写下的位。[Links106](src/Links106.lean) 把这种约束写成异或等式。[Direction106](src/Direction106.lean) 的 687 个节点中，340 个分支末端给出矛盾，其余四个末端分别保留参考运动、左右镜像、向右扫描和向左扫描。扫描时有 27 条已定义的边同向，仅 D0、D1、E1、N1 可能例外。这里的 0、1 表示参考边号。
2. **参考运动与镜像。** [Colors106](src/Colors106.lean) 将读写约束归入两个连通分量。[Decode106](src/Decode106.lean) 恢复机表。8 张表在空带上的 128 种启动都归于立即缺项、单向扫描或相对读头的配置重复。单向扫描和重复一旦成立，就能证明以后永不停机。
3. **其余运动。** 在全零带上每到一格新的前沿，向前的一步就到下一格。若向后退，接下来两步必向前，且不可能在中途遇到缺项。[Jump106](src/Jump106.lean) 把这两类运动压成耗时 1 或 3 的一段，只需再记住身后一位。
4. **倒推能停的前沿。** [Rank106](src/Rank106.lean) 的 `live` 给出有限停机所需的列选择，`cap` 给出每个入口的剩余步数上界。例如 E1 若反向，原试验在时刻 360 至 363 的 P0、E1、O0、P0 迫使两次回读，排除了它从标准入口停机的可能。初态直接选 E 时，身后的位可能不同，单独给出 7 步界。[sweepingBound](src/Limit106.lean) 对真实剩余停时作强归纳，统一取最大值 15。

达界的 [peakTable](src/Peak106.lean) 从空带 A 出发经过 `ACMGHIBKDOPEJOPN`，第 15 步后缺项。它用 817 个初始标记复现长试验。另一个 [sweeping](src/Sharp106.lean) 实例用 456 个，读头净向右移动 1,353 格。**456 是复现时改变运动路线的最低代价**。这里没有求出让空带停时恰为 15 的最低标记数。

## 与官网条件的关系

[Site106](src/Site106.lean) 的 `Site` 与题面的两项要求使用同样的全零带、整数坐标、缺项停机和时间界。若这类表真停机，官网要求有反例 n ≤ 2t+4 ≤ 34。[beyond](src/Site106.lean) 逐个核对了 4 到 34 的偶数，全部有分解。

因此，对能复现试验的固定表，符合题面两项条件当且仅当它在指定空带起点永不停机，且强哥德巴赫猜想为真。[Frozen106](src/Frozen106.lean) 从官网返回的 Lean 命题提取存在式，仅加入一行 `Nonempty (Control (readRows M)) ∧`。`interfaceCheck` 直接使用 `restricted`，类型由 Lean 按定义相等核对。后者证明，在存在量词中加入复现要求，得到的命题恰与强哥德巴赫猜想等价。逆向选原始 Pair16，它从空带 A 永远右行。这没有判定强哥德巴赫猜想，也没有判定未加限制的 16 态存在性。

## 稀疏输入与两张单行表

扫描分支中，[Fresh106](src/Fresh106.lean) 用最不利方向下仍能刷新最远位置的时刻组成 456 对。每对来自同一个状态的两列，两格都是首次访问，且所有配对互不重叠。每对必须贡献一个初始的 1。这就解释了 455 与 456 的分界。

少于 456 个 1 时，[Map106](src/Map106.lean) 确定读头可见区间为 [−4,10] 或其镜像。区间内只能有原来两枚标记或逐位取反后的 13 枚标记，再按方向反射。区间外可任意指定，反向充分性由 [extend、realize](src/Examples106.lean) 给出。三种参数组合产生 8 张两两不同的表。

对确定的 {7,9} 输入，全局极性和镜像消失。第二张表同时交换 B、L 的两列，并反转 G0、H0、H1 的写入位。[Twin106](src/Twin106.lean) 证明，在临时字段外两张表的内容相同，在字段内以相反极性保存同一段数据，退出时恢复。对任意 n ≥ 4，把两枚标记放在 n−4 和 n−2，从 A 启动即可得到下列结果。

- 有素数对时，两表同时输出第一项最大的有序素数对，接着一直向右走。
- 无素数对时，两表同时在 N 的缺项停机。停时 t 满足 n ≤ t+3。

第二张表从全零带 G 出发，第 4 步在 B，读头相对坐标 −1、0 同时为 1。第 6 步已到达 A 的永久右移区。[blankTwin](src/Rows106.lean) 说明 R105 的单标记不变量无法直接沿用。两轮保留的信息不同，R105 不指定状态名但保留五段读写和方向，R106 只保留整串状态与最终停机。

## 改表距离与讨论区的复核

针对 [xlian206 对 R105 的复核及问题](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-21007375)，考虑 [NidoSen 的 Quick16](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415) 以及 [CannonWWW 的其他两张基表](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20995614)。用压缩后的 A 至 P 编号，三表只在 P1 的 `0Lk` 不同，k 分别为 M、C、N。旧 17 态编号中的 Q1 对应这里的 P1。

一格指“状态 × 读入位”的一条完整指令。改变写位、方向、目标中的任意多项或改成缺项，合计记一格。允许同时重命名全部状态，不对纸带作符号反转或左右反射。[Gap106](src/Gap106.lean) 按部分单射为剩余各行计算低估值。由 [Distance106](src/Distance106.lean) 证明，对所有 k ≠ A，任意置换均需至少 4 格。下界甚至允许 Pair16 的 D0、M0 在保留写 0 向右的前提下跳向任意状态。

取 R105 的 D0=M0=`0RC`，交换 A 和 N，达到下界。用 Quick16 的名字列出具体改动。

| 表格 | 基表 | 改后 |
|---|---|---|
| A0 | `1LF` | `---` |
| A1 | `1LG` | `1RC` |
| C0 | `0LA` | `0LM` |
| P1 | `0Lk` | `0LA` |

因此三张基表的[改两格搜索及 Quick16 的三格检测态搜索](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20995492)都碰不到 R105 九张表。[Baymax-ray 的左探构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20996854)本身有 17 态。如果只把新 Q 行塞到一个旧状态，改 M0 和该行两格，最多 3 格，也碰不到。允许更多改动或重新设计入口的路线仍可研究。

## 本地复核

使用 Lean 4.36.0，Mathlib 固定到 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，Python 3.10 以上，仅标准库。先看 [模块顺序](order.txt)、[构建与重放记录](logs/modules.log)、[模拟记录](logs/audit.log) 和 [署名](NOTICE)。压缩包包含全部本项目所需 Lean 源码。Mathlib 与 Lean 需在本地提供。

```sh
python3 -B check.py --data-only
# 在已有对应版本 Mathlib 的环境运行。Windows 可用 py -3.12 代替 python3。
lake env python3 -B /path/to/tm16-control106/check.py
```

第一条校验清单，重建 7 份证书源码并逐字节比较，随后独立模拟。第二条还会在新目录里严格编译 35 个模块并逐个调用 leanchecker。可指定 `--work 新目录` 保留检查文件。发布时核对 11 个沿用模块与 R105 的源码一致，沿用这些模块已通过的重放记录。其余 24 个模块本轮逐个严格编译并重放。Python 搜索只生成证据，Lean 逐项验证。有限模拟覆盖 128 个空带起点、两个扫描例子、41 个双标记输入和 16 种 P1 目标下的改表实例。全称结论见 Lean 证明。
