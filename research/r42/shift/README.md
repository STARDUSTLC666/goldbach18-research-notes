# 空带启动为什么要单独计算状态

**结论只适用于指定的回写结构。** 已有一般的十九态构造。这里的下界不能外推到所有二符号单带机器，也未解决 #9250。灵感来自 [Kevinsonal-1 的二十态对照构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20764090)。采用本仓库的 [FastCoreSkeleton](FastCoreSkeleton.lean) 语义及其注明的来源。

| 假设逐行累加 | 所需状态 | 主定理 |
|---|---:|---|
| 采用 [Shift 的 35 个动作](structure.md)，入口 O，兼容角色可共用状态，C0、u0、w0 开放 | ≥ 19 | [Shift.lower](Bound41.lean) |
| u0、w0 都左移至 v 或 w，写位任意 | ≥ 20 | [Shift.twentyNeeded](Local41.lean) |
| 再要求 C0 停机 | **最少 21** | [Shift.atLeast21](SeedBound42.lean) 和 [exact_minimum](Exact42.lean) |

`Exact42.lean` 的 `witness` 从状态 0 启动，经 28 步到达 C(2,2)，入口为 12，停态为 14。`verified` 证明所有输入的两条更新、单位边界、停机、启动和入口与停态不同。核心使用 19 个状态，另外两个启动状态依次写 1 右移。

## 只多一个状态为什么不够

由[转向分类](Local41.lean)可知，可能满足完整规则的接线只剩四组。任何核心角色都无法从[空带启动](boot.md)。若额外的起始状态读零后回到自己，就会单向漂移。若进入核心，纸带至多在相邻一格有 1。

1. [单格分析](seed.md)有 608 种参数组合。604 种均有有限前缀和停机或无限漂移的证明。仅剩两种极性都为 0、从 L 开始且右邻为 1 的四组接线。
2. [长前缀](long.md)证明这四组会在第 962 或 964 步到达 C(8,2)，此前从未经过 C(2,2)。
3. 若以后能到 C(2,2)，由规定的数对规则又能到 C(8,2)，便出现了重复。[Progress42](Progress42.lean) 证明这与完整规格矛盾。由任一合法数对出发，若最终不停机，就必须抵达任意大的数对。周期轨迹的全部构型却能取自有限前缀。[Blank42](Blank42.lean) 把这个结论延伸至启动过程。停机后的 `none` 不算运行构型。

证明使用完整双向纸带和正步可达性，没有给成功路径设时限。这里的无重复定理以 `Spec` 为前提，与[另一张 R 起态表](../motion/README.md)的猜想分开。

[顺序](order.txt) · [本轮 34 个模块的编译与重放记录](audit.txt) · [有限回归脚本](sample41.py) · [复验命令](../README.md)
