# Relay17 的状态 0 版本与停机时间上界

[RelayTarget.lean](src/RelayTarget.lean) 中的 `TM17.Relay.suppliedTarget` 证明了对照[公开题面](https://www.goldbach.tech/api/task?lemma=L-goldbach-tm-goldbach17-blank-search)的一个变体。下表列出了唯一的改动。

| 版本 | 初始配置 |
|---|---|
| 题面 `PublicGoal` | `(0, fun _ => false)` |
| 已证 `suppliedTarget` | `(0, stream.2)` |

初态编号、17 态二符号转移类型、运行与停机定义、反例定义，以及停机等价式和时间上界均保留。对照基于 2026-12-28 保存的题面快照。`publicShape` 用定义相等核对空带实例，[target_audit.py](target_audit.py) 逐字核对这两个命题表达式的差异。

**空带目标仍未解决。** [RelayInfinite](src/RelayInfinite.lean) 的 `unboundedSupport` 严证输入纸带右侧有无穷多个 1。[RelaySquares](src/RelaySquares.lean) 给出了由平方数直接计算这些位置的方法。对归一化表 `machine0`，真正空带上的状态 0 只会向右移动。`blank0` 给出任意时刻的配置，`sameTableBlank` 证明该固定表满足原空带规格当且仅当强哥德巴赫猜想成立。

## 停机时刻所能涉及的行

令 t 为普通转移步数。运行 t 步后处于未定义的指令才叫在 t 时刻停机。再尝试一次转移，时间索引 t+1 处的运行结果为 `none`。

[RelayBudget](src/RelayBudget.lean) 中的 `timedFirst` 证明，如果在 t 停机，令 4+2k 为最小偶数反例，则

```text
k ≤ t
k² + 14k ≤ t + 10
```

当 k>0 时，前 k 个成功行的有限输入包含首行 4，末行为 4+2(k−1)。它与无限输入在右侧至少到坐标 (k−1)²+16(k−1)+5 一致。有限输入通过所有检查后一直向右移动。若 t+1 仍在这个界内，局部性就会迫使两个输入均在时间索引 t+1 返回 `none`，产生矛盾。这也解释了证明里为何要计入第一行读头右边的五个纸带格。

由此 `budget` 给出题面所需的反例 n≤2t+4。`haltBad` 则给出停机当且仅当存在偶数反例。这些结论都以给定的无限输入为前提。

## 状态重编号

[RelayZero](src/RelayZero.lean) 同时交换原表 A 与 B 的行号和所有转移目标。`run0` 证明在任意输入和任意时刻，状态经此置换、纸带不变。`haltAt0Iff` 证明精确停机时刻不变，`machine0Spec` 将两个目标同时落实到[下表](label0.txt)。这里 A 的编号为 0，对应原表 B。

```text
0RA1LM_0RK0RB_1LJ1LP_0RE1RI_0RE1RO_0LM0RF_1LG0LH_1LI1LH_0RL1RB_0LJ1RQ_0RD1RN_1RF1RL_0LG1RA_0RA0RN_0RE1LC_0LP0LC_0RL---
```

[主说明](README.md) 仍按原表讲解内部流程，复核命令适用于整个目录。另可运行以下命令检查两张表的 34 项对应关系和命题文本。

```bash
set -euo pipefail
python3 -B target_audit.py | diff -u logs/target.log -
```
