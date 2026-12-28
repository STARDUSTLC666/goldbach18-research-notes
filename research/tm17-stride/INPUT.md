# Stride17 的奇数步进与单个偶数判定

一张固定的 17 态表可以从指定输入出发，判定一个偶数是否没有两素数分解。对每个偶数 n ≥ 6，Lean 证明了两个结论。

- 从 `pair' (n−3) 3` 出发，机器停机当且仅当 `Rows.Bad n` 成立。
- 如果它在第 t 步停机，则 n ≤ 2t + 4。

这两个结论分别是 [StrideDecision.lean](src/StrideDecision.lean) 的 `haltIff` 和 `budget`。输入含有 n 的一元编码，**不能据此推出空带停机等价式**。具体说，固定表从 A 和全零纸带出发，经 A0、K0、D0、O0 四次移动即到达 J，右方全空，此后 J0 使读头一直向右。17 态空带搜索问题仍然开放。

## 两处控制变化

沿用 Dual17 的相对坐标。记 [k] 为 k 个连续的 1，状态字母读取右邻格。图示之外全是 0。数对入口在 B，成功信号在 J。

```text
pair' p q    11 0^(p−1) B0 [q+1]
signal p q   [p+1] 0 [q+1] 00 J0
```

[StrideTrial.lean](src/StrideTrial.lean) 的 `board` 按 A 至 Q 编号 0 至 16，每行先列读 0 的动作，再列读 1 的动作。E1 没有下一步。J0 允许任填一个动作或停机，共 69 种选择。上面的固定表采用 J0 = 0RJ。

```text
1RK1RA_0LE0RB_1LQ0RC_0RO1LP_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_???1RQ_1RD1RN_1RF0RL_0LG1RB_0RB0RN_0RJ1RM_0LD1LP_1LB1RC
```

Dual17 在一次拒绝后把 (p,q) 送到 (p−1,q+1)。现在把 C0 从 1LB 改为 **1LQ**，把原来空出的 Q0 设成 **1LB**。连续两次写入 1 并左移，直接到达 (p−2,q+2)。如果 q 是大于等于 3 的奇数，跳过的 q+1 一定是大于 2 的偶数。p 为奇数就能按此规则一直降到 1，最终由 E1 停机。

## Lean 证明的范围

- [StrideDrop](src/StrideDrop.lean) 的 `leftZ` 和 `rightZ` 分别处理左合数、左素右合两条路径。左右边界之外可以附任意有限布尔串，经过拒绝后保持不变。两数均为素数时，`doubleZ` 证明到达原来的成功信号。
- [StrideLine](src/StrideLine.lean) 的 `firstSlotIff` 和 `exhaustedIff` 适用于所有奇数 p ≥ 1、q ≥ 3。首次读到 J0 的数对恰为总和等于 p+q、右项至少为 q 的分解中右项最小者。若无这样的分解，机器在 E1 停机且从不读到 J0。任意 J0 填法都满足这两个定理。
- [StrideGain](src/StrideGain.lean) 的 `sumIff` 证明对每个偶数 n ≥ 6，从 (n−3,3) 出发能到达 J0 当且仅当 n 有两素数分解。[StrideDecision](src/StrideDecision.lean) 进而取 J0 = 0RJ。成功信号处的右半带全是 0，`successLive` 保证此后永远有下一步。
- `Stride.exactTime` 和 `Stride.sameFirst` 将新旧扫描从同一奇数入口到达的首次成功配置和时刻对齐。每次拒绝的两格写入比原来多一步，省去紧接着的整个偶数对。因此该轮净节省恰为 `Dual.dropTime (p−1) (q+1) − 1`，累加值由 `Stride.saved` 给出。`strictGain` 证明只要初始奇数 p,q ≥ 3 且首对失败，全行至少节省 p+3 步。

## 复核样例和边界

`Stride.row98` 严格证明从 (89,9) 出发首次成功为 (79,19)。下表是 [input.py](input.py) 按绝对坐标独立模拟到首次读到 J0 的步数，未计 J0 本身。

| 输入 | Stride17 | Dual17 | 节省 |
|---|---:|---:|---:|
| (89,9) | 1,617,663 | 2,149,603 | 531,940 |
| (95,3) | 2,520,675 | 3,468,395 | 947,720 |

脚本逐格核对 Lean 表，并比较 121 个奇数输入的实际终点和最小分解。另作两项限步测试。对 69 种 J0 和 17 种起始状态共 1,173 个空带组合，20,000 步内没有到达任意标准奇数入口 p,q ≥ 3，其中 60 个已停机，1,113 个未定。对 69 种 J0 从 `signal 7 5` 出发，同样步数内没有到达 `pair' 11 3`，其中 30 个已停机，39 个未定。这些数字仅描述有限轨迹，不能排除更长路径或其他编码。

[空带启动的全时间分类](README.md)已覆盖上面的 1,113 个未定分支。由成功信号出发的限步测试仍单列。

## 本地复验

采用 Lean 4.36.0 和 Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，需要 Python 3.10 或更高版本。先在已构建的同版 Mathlib 工程执行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"`，确保各路径为绝对路径，然后进入本目录运行以下命令。

```bash
set -euo pipefail
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B input.py | diff -u logs/input.log -
```

[check.sh](check.sh) 按 [order.txt](order.txt) 在临时目录中单线程严格编译全部 26 个模块，对每个模块运行 `leanchecker`。编译和内核重放记录在 [logs/check.log](logs/check.log)，模拟记录在 [logs/input.log](logs/input.log)。来源、改动和许可见 [NOTICE](NOTICE) 与 [LICENSE](LICENSE)。
