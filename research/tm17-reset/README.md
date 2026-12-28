# ResetD 的 17 态合并、启动与下降障碍

这组表能从空带启动，对所有双素数输入都能做正确合并。**实际空带轨迹第一轮就漏掉了规定的下降。** 它随后不断添加相同的六格区块。Lean 证明了整个空带轨迹永不停机且配置互不重复。这种增长不依赖素数分解，不能由此推出强哥德巴赫猜想。17 态空带停机等价问题仍然开放。

## 状态和表

Lean 使用 A 至 Q 对应 0 至 16，D 启动，B 是数对入口，E 读 1 时停机。读 0 和读 1 的动作依次列出，`---` 表示没有下一步。沿用 [skayla2007 的已收录证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/72da4dbca55f66fa6244700cfb5bf848726a9e13/lean/Conjectures/Goldbach/TmGoldbach18BlankHalt.lean) 中的数对编码和倒序试除方法，删掉原 Q，原 R 改名 Q。下表对应 `TM17.ResetD.original`。

```text
A 1RK 1RA    B 0LE 0RB    C 1LB 0RC    D 1RO 1RK
E 0LG ---    F 1LM 0RF    G 1LG 0LH    H 1LH 1LI
I 0RA 1RL    J 0RK 1RQ    K 0RD 1RN    L 1RF 0RL
M 0LG 1RB    N 0RB 0RN    O 1LP 1RB    P 0LJ 1LP
Q 0LP 1RC
```

以下结果对 C0、C1、Q1 **任意填法**全部成立。每槽允许写入 0 或 1，左移或右移，跳转到 17 个状态之一，或者无下一步，共 69 种。总计 69³=328509 种填法。证明直接量化三个参数。

[ResetDFree](src/ResetDFree.lean) 的 `allInputs` 进一步证明，从 B 或 D 进入时，无论初始整张纸带为何，所有这些填法在任意时刻的运行结果完全相同。唯一进入 J 的动作是 P0，它在读头右邻留下一个 0。因此 J1 进入 Q 后必读 0，Q1 不可能执行，C 也没有其他入口。

## 能够证明的合并

以读头为坐标 0，`pair p q` 表示 B 状态，只有 −p−1、−p 和区间 [1,q] 为 1。整带类型为 `Fin 17 × (ℤ → Bool)`。空带第 87 步到 `pair 4 2`，任何 `pair 1 q` 经一次移动读到 E1，再下一步无定义。

[ResetDBase](src/ResetDBase.lean) 使用与 Split17 相同的试除计数，K0 保留零。记 T(n) 为从 n−1 开始试除的精确代价 `testTime n`。p 为素数时，D0、O1、连续 q−1 次 B1 共 q+1 步进入右试除，q=2 也适用。[ResetDJoin](src/ResetDJoin.lean) 的 `merge` 给出任意素数 p,q 的确定到达时刻。

```text
pair p q → pair (p+q) 2
步数 = T(p) + q+1 + T(q) + 2(p+q)+13
```

其中右试除成功后的最后 2(p+q)+13 步由 `reset` 证明。机器先创建两个 1，经两次反向扫描回到第一段，再把旧两段写成新的左项。该局部证明还允许边界之外接任意有限布尔串。

## 实际空带为什么失败

[ResetDGrowth](src/ResetDGrowth.lean) 的 `fromBlank` 从第 152 步开始给出一列完整配置。令 W=111010，X(m) 表示 D 在 W 的第一个 1 上，非空部分恰为 W 的 m 次重复后接 11011。Y(m) 把尾部改为 11。第 152 步为 X(1)。

| 起点 | 终点 | 精确步数 |
|---|---|---:|
| X(m) | Y(m+1) | 48m+54 |
| Y(m) | X(m) | 48m+22 |
| X(m) | X(m+1) | 96m+124 |

原因是向右穿过一个 W 需 38 步，反向经过它需 10 步，两个尾部各有固定处理路径。[ResetDOrbit](src/ResetDOrbit.lean) 的 `forever` 和 `nonrepeating` 覆盖所有时刻。若任一完整配置重现，之后出现过的每个配置都能在某个固定的有限前缀内找到。但 X(m) 中有距离读头任意远的非零格，与有限前缀的距离上界矛盾。

[ResetDMiss](src/ResetDMiss.lean) 进一步排除任意长等待。由 (3,3) 出发会在 545 步后停机，所以空带上的 (4,2) 永远到不了应有的下一对 (3,3)。从左合数输入 (6,4) 出发第 1579 步停机，从右合数输入 (3,9) 出发第 1474 步停机。两者均无法到达 (p−1,q+1) 或 (p−2,q+2)。只改这三个自由转移不能修复下降。

## 复验

采用 Lean 4.36.0、Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 和 Python 3.10 或更新版本。先在已构建的同版 Mathlib 工程运行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"`，确保路径为绝对路径。再进入本目录执行下列命令。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

[check.sh](check.sh) 把十个源码模块复制到全新临时目录，按 [order.txt](order.txt) 单线程严格编译并重放内核。[日志](logs/check.log) 保留 42 项公理查询，只涉及 `propext`、`Classical.choice`、`Quot.sound` 的子集。[audit.py](audit.py) 直接读 Lean 表，遇到任何自由槽即报错，以绝对坐标复核 81 个双素数输入、40 轮增长和三个停机样本。[ResetD.py](ResetD.py) 另含将 A 与 D 互换后的表，供需要 0 作为初态时参考。有限检查只作交叉验证。

上游归属、修改和第三方出处见 [NOTICE](NOTICE)。研究和复核由 OpenAI Codex 辅助。
