# Bridge17 从空带到下一行的试除入口

新控制段在 10 步内把双素数的成功配置改成下一行的试除入口。它直接使用当前纸带上左右两段的长度，右端只需要两个空白格。Lean 同时证明了入口的算术含义、两种控制表的空带启动，以及三个具体启动样例为何还不能解题。

**17 态空带挑战仍然开放。** 当左项或右项是合数时，控制段还需正确退到同一行的下一个候选，穷尽时还需停机。三个已验证的空带样例都有无限后继，但都没有完成规定的搜索。

**[回撤的距离下界](DISTANCE.md)**　对于这里的两族表，如果要求从任意奇素数对 (p,3) 开始均不误收下一对 (p+2,3)，那么从 p+3 的合数出口到下一对的规定试除入口至少要用 2p+8 步。此要求强于只考察全零带的官网题目。

## 十步换行

用 [k] 表示 k 个连续的 0，字母放在读头读取的格子前。省略的外侧可以接任意有限串，继续往外全为 0。设 s = p+q，p、q 都是素数。

```text
pair       101 [p−1] B1 [q+1] 11 00
accepted   1 [p+1] 1 [q+1] D11 00
shortened  1 [p+1] 1 [q−1] B1 000 11
```

[BridgeCore.lean](src/BridgeCore.lean) 保留 Relay17 的试除算法。素数通过时，D1 进入 Q。读 0 启动右项测试，读 1 执行复位。两套控制表的读写序列如下。

| 控制表 | 从 accepted 到 shortened 的十条指令 | 可另行填写的格子 |
|---|---|---|
| basic | D1 Q1 C0 E0 O1 P1 P1 P0 E0 O0 | C1、D0、E1、J0、J1 |
| reverse | D1 Q1 D0 C0 E1 J0 O1 O0 C0 E0 | C1、J1、P0、P1 |

[BridgeStep.lean](src/BridgeStep.lean) 的 `ten` 证明以上局部动作适用于任意 p 和 q ≥ 2。若两者为素数，`transfer` 从原始入口连到新入口，总步数为 T(p)+q+4+T(q)+10，其中 T 是 Split17 的完整试除时间。该证明对表中所有空槽填法成立。

新入口对应左项 s、右项 2，新总和为 s+2。左项从除数 q−1 往下试。[BridgeCore.bounded](src/BridgeCore.lean) 证明找到的是不超过指定上限的最大因数，输出标记为该因数减 1。只要 s 为偶数且 q ≥ 3，因数 2 一定在范围内，[nextComposite](src/BridgeStep.lean) 便能保证标记非零，到达 D 读 0 的拒绝分支。这个上限不能直接用于判定任意整数是否为素数。

## 从 P 启动，接上 q = 3 的有效复位

下表是 [BridgeOdd.lean](src/BridgeOdd.lean) 的 `odd`。各行按 A 至 Q 排列，行内依次为读 0、读 1，P1 是唯一的停机格。P 按从零开始的编号为 15。

```text
0RK0RA_0RB1LM_1LE1RA_1RC1RQ_0RB1LJ_0LM0RF_1LG0LH_1LI1LH_0RL1RA_0LO1RA_0RD1RN_1RF1RL_0LG1RB_0RB0RN_0LC0LO_1LD---_0RL0RD
```

| 从全零纸带 P 开始的步数 | 状态与相对纸带上所有 1 的位置 | 意义 |
|---:|---|---|
| 45 | D，−10、−5、0、1 | 直接构造出 (3,3) 的成功配置 |
| 55 | B，−8、−3、0、4、5 | 下一行 (6,2)，左项从除数 2 开始 |
| 104 | D，−7、1、5、6 | 找到 6 的因数 2，标记为 1 |

第 45 步的图样是启动阶段直接写出的，未执行对 (3,3) 的完整试除。已有的局部复位定理从这里就能应用。随后应继续试 (5,3)。实际表每 50 步在左侧加入六格，回到相同右侧形式。`ray`、`alive` 和 `avoidPair` 分别证明这个递推、全时存在后继，以及任何时刻都到不了任意外侧串的标准 (5,3) 入口。

## 从 J 或 A 启动，检验 q = 2 的限制

[BridgeBoot.lean](src/BridgeBoot.lean) 的第一套填法 `seed` 从 J 和全零纸带在第 41 步精确到达标准 (2,2)，第二套填法 `alt` 从 A 的第 52 步到达 (2,2)，左外侧多一个 1。这些外侧内容不会影响已证明的动作。

```text
seed  0RK0RA_0RB1LM_1RE---_1RJ1RQ_1LO1LJ_0LM0RF_1LG0LH_1LI1LH_0RL1RA_1LD0RD_0RD1RN_1RF1RL_0LG1RB_0RB0RN_0RB1LP_0LE0LP_0RL1RC
alt   0RK0RA_0RB1LM_1RE0RD_1LJ1RQ_1LO1LD_0LM0RF_1LG0LH_1LI1LH_0RL1RA_1LC---_0RD1RN_1RF1RL_0LG1RB_0RB0RN_0RB1LP_0LE0LP_0RL1RC
```

当 q=2，十步复位的下一轮上限只有 1。每个左项都会输出零标记。因而这两个启动都反复增加左项 2，错过所有合数分支。定理 `ignoresAll`、`plusTwo` 和 `indefinitely` 对两族表的任意填法都成立。后续设计可以考虑从总和 6 的成功图样启动，避免这一退化。

## 复核

使用 Lean 4.36.0、Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 和 Python 3.10 或更新版本。请包含 Mathlib.NumberTheory.LSeries.PrimesInAP。先在已构建的同版 Mathlib 工程中执行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"`，确保路径为绝对路径，再进入本目录执行以下命令。

```bash
set -euo pipefail
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

[check.sh](check.sh) 在临时目录中逐个严格编译并重放 [order.txt](order.txt) 中的十二个模块。[audit.py](audit.py) 独立按绝对坐标模拟三个空带入口与 192 次完整的双素数转移，有限复核结果不作为 Lean 证明的前提。记录见 [logs/check.log](logs/check.log) 和 [logs/audit.log](logs/audit.log)。来源与许可见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
