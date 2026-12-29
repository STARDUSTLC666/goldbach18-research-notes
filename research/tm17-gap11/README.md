# R82 · 11 态单标记素性测试与通用试除定理

输入是一条双向二符号带，起态 0，读头在坐标 0。对任意整数 n≥2，只在坐标 n 写一个 1。其余格为 0。两张表只有第 2 号状态的两项动作不同。

| 表 | 恰好在 t 步后停机的充要条件 |
| --- | --- |
| `machine true` | n 是素数，且 t = n+1+testTime(n) |
| `machine false` | n 是合数，且 t = n+1+testTime(n) |

这里停机指已执行 t 个合法动作、下一步无定义。`testTime(n)` 是从除数 n−1 向下试除到第一个命中所需的步数，在 [SplitJoin](src/SplitJoin.lean) 及 [SplitTrial](src/SplitTrial.lean) 中递归定义。[Gap11](src/Gap11.lean) 的 `view_single` 严格确认了唯一一个 1 的位置。`single_time`、`prime_iff`、`composite_iff` 覆盖所有 n≥2，包括另一条分支永不停机。

这项结果提供了一个可以嵌入更大机器的子程序。n 由输入标记的位置给出。全零带不提供这个参数，两张表均会一直右移，见 [blank_never](src/GapList.lean)。它们本身没有搜索哥德巴赫反例，也没有证明 11 是最少状态数。

## 六个独立符号

[ColorCore](src/ColorCore.lean) 的 `Rules` 只要求 20 项动作及其对应的状态编号。`Code` 的 u、r、x、y、g、z 都可取 0 或 1。u 表示已计入的长度，r 表示余数，x 和 y 是计数中途的两个区段，g 表示待试除数的长度，z 是输出左侧的一个格子。每个区段有自己的符号约定。

对任意 e,t≥0，`bounded` 从 `trial c j e t l r` 出发，令 N=e+t+2，在精确的 `trialCost e t` 步内进入 `gate c j N a l r`。其中 a+1 是 N 的不超过 e+1 的最大正因数。输入两端的 l 和 r 可任意指定。令 e=N−2,t=0 就有 a=N/minFac(N)−1，因而 a=0 当且仅当 N 为素数。

[ColorWire](src/ColorWire.lean) 在 11 态上实现了所有 64 种选择，出口 D 的两个动作均可自由指定。`wire_run` 给出这整个族的统一证明。单标记测试只使用 (1,1,1,0,0,0) 这一组。

## 用于修改 Ascent17

[ColorAscent](src/ColorAscent.lean) 把同一定理用于本轮的全零带 Ascent17，符号取 (1,1,0,0,1,1)。`edit` 和 `full` 只要求保留 1、5、6、7、8、10、11、12、13、16 这十个状态的指令。其他七个状态 0、2、3、4、9、14、15 的 14 项动作可任意改写，**从标准试除入口到出口的运算结果和精确耗时**保持不变。结论截至进入状态 3 为止。如何启动、如何到达下一次试除以及是否停机，都须对新表另外证明。

## 连续输入

对有限序列 n₁,…,nₖ，每项至少为 2，依次在 n₁、n₁+1+n₂、… 处置 1。[exact_time](src/Gap11.lean) 证明以下递推给出的时刻与真实停机时刻完全一致。

1. 初始偏移 a=0。读入长度 n 后，令 v+1 为 n+a 的不超过 n−1 的最大正因数。这段耗时 n+1+trialCost(n−2,a)。
2. `machine true` 在 v=0 时停，`machine false` 在 v>0 时停。如果继续，另走 v 步，下一段的偏移为 v。
3. 所有段都处理完仍未停机时，机器移入右侧全零区并永远运行。

因此 `machine false` 每次继续时偏移均为 0，恰在序列含有合数时停机，见 [composite_list](src/GapList.lean)。对 `machine true`，上一段的余量会改变下一段的检测。输入 [4,3] 时，第一段给出偏移 1，第二段检查 3+1 在 2 以内的因数，整次运行不会停机。`offset_example` 形式化验证了这个例子。

## 复核

使用 Lean 4.36.0 和对应版本的 Mathlib，令 LEAN_PATH 指向依赖的绝对路径。每个模块独立编译并由 leanchecker 重放。运行下列命令可复核文件、证明和样例。

```sh
sha256sum -c SHA256SUMS
bash check.sh
python3 audit.py
```

[严格重放记录](logs/check.log) 覆盖 11 个模块。[独立模拟](audit.py) 逐步执行手写转移表，对照独立的算术计时。每张表检查 n=2…40 及长度至多 3、各项在 2…9 之间的 585 组序列。[样例记录](logs/audit.log) 用于发现实现错误。全称结论来自 Lean 证明。许可和来源见 [NOTICE](NOTICE)。
