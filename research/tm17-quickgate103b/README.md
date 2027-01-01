# R103b · Quick16 从报警到真停机，前 200 步的精确限制

同一条空带轨迹有两个结果。第一，给 [NidoSen 的 Quick16](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415) 加一个状态，原表只改一个跳转，就能在第一个报警时刻真停机。第二，若坚持只用 16 态，在机表里留一条未定义指令，**只要复现了 Quick16 前 200 步的写入位和移动方向，便必定恰在执行完 200 步后停机**。即使允许任意改写整张表，并且完全不指定各步处于哪个状态，这个限制仍成立。

[官网 16 态任务](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)要求停机时间 t 对应一个 4 到 2t+4 之间的偶数反例。t=200 时上界为 404，Lean 已逐项排除这一范围。要在 16 态内保留真停机能力，必须在前 200 步内改变至少一次写入或移动。这个结论允许其他算法、初始布局生成过程或运行节奏。

## 给 Quick16 加一态

以下字母从 A 到 Q 编为 0 到 16。初态 A，全零双向纸带，读头在原点。每组前后各三个字符依次对应读 0、读 1。每个动作指定写入位、移动方向和后继状态，`---` 表示没有指令。完整 [Gate17 表](gate.txt) 如下。

```text
1LF1LG_0RK1RB_0LA1RC_0RC1LO_0LJ0RO_1RF1LM_0LH0LG_1LI1LH_0RB0RL_0RJ0RO_0RN0RD_0RF1RL_0RC1LG_1RN1RC_1LP1RO_0LE0LQ_---1LG
```

[Quick16 原表](table0.txt) 的 M 状态有两个入口。F1 向左移动时留下 1，P1 向左移动时留下 0。这一格恰好在新读头右边。于是只需把进入 M 的第二条路径引向 Q，便可用状态记住右邻。

| 表项 | Quick16 | Gate17 |
|---|---|---|
| P1 | 0LM | 0LQ |
| Q0 | 无 Q 状态 | 缺失，真停机 |
| Q1 | 无 Q 状态 | 1LG |

[Gate17.project](src/Gate17.lean) 对任意整数坐标纸带都成立。把 Quick16 的 M 按右邻是否为 0 分成 Q 与 M，其余状态原样保留。若读到 M00，Gate17 当场无指令。否则双方各执行一步，纸带、方向和状态映射仍然对应。这里的右邻只用于证明映射，图灵机本身每步只读当前格。

[GateCertified](src/GateCertified.lean) 的三个关键结论如下。

* `stops` 证明执行 t 步后停机，当且仅当 Quick16 恰在 t 首次报警。
* `leastAt` 证明此时存在最小偶数反例 n。读头相对纸带上恰在 2 ≤ i < n 的位置写有 1，且 (n+1)²+301 ≤ 2t，另有 n ≤ 2t+4。
* `publicGoal` 给出已验收的 [17 态任务](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484) 相同 Lean 命题的一个具体见证。其证明使用 Gate17 的表。原 17 态验收工作归 dukedomlyx 与 OpenAI Codex，Quick16 及压缩观察归 NidoSen 与 OpenAI Codex。本包沿用这些工作和 R102 的运行定理。

本结果没有替代原验收记录，也没有证明或否证强哥德巴赫猜想。

## 16 态到哪里必须分叉

比较者都是从全零带出发的确定型二符号机，可任意选起态。每步只比写入和移动。起始带相同且此前的写入、移动相同，故每步所读符号也相同。[Prefix201](src/Prefix201.lean) 直接核验相同的 201 个动作来自 Quick16 与 Gate17 的空带运行。

| 条件 | 精确结果 | Lean 入口 |
|---|---|---|
| 前 201 步相同 | 至少 16 态。若恰为 16 态，32 个表项必须全部实际使用 | [least、use32](src/Limit201.lean) |
| 前 201 步相同，并有未定义指令 | 最少 17 态，由 Gate17 达到 | [least](src/Limit201.lean) |
| 16 态且留有未定义指令 | 最多相同 200 步，由 [near](near.txt) 达到 | [cutoff](src/Limit201.lean) |
| 16 态且留有未定义指令，前 200 步相同 | 不论第 201 步想做什么，都恰在完成 200 步后真停机 | [whole200、invalid](src/Stop200.lean) |
| 16 态且留有未定义指令，仍能完成第 201 步 | 最多相同 199 步，由 [branch](branch.txt) 达到。该表第 427 步后也误停 | [sharpLive、early](src/Live199.lean) |

更完整地说，[exactCriterion](src/Stop200.lean) 证明在复现前 200 步的 16 态机中，满足官网的停机等价及时间界，当且仅当该表全部有定义且强哥德巴赫猜想成立。全定义表永不停机，因此沿此方向仍须独立证明猜想。

## 为什么能覆盖任意改表

1. [End200](src/End200.lean) 从读写和移动规则得到前 200 步的状态序列，并证明下一次读取的是 0。
2. [Exclude201](src/Exclude201.lean) 取 14 个时刻。若其中两个共用一个状态，由确定性，读入相同的后续动作就必须一致。已观察到的动作会产生冲突，因而这 14 个状态两两不同。其余两个状态可任意命名。
3. [证明生成器](certify.py) 枚举其余状态归属并合并必定相等的状态。末端只要求有一个读 0 的动作，完全不指定该动作的写入、方向或后继。每个分支要么矛盾，要么被迫填满 32 个表项。
4. [Reader201](src/Reader201.lean) 将 64,839 个证明节点转为 [Rules201](src/Rules201.lean) 中的引理应用。Lean 内核检查证明项，随后 `leanchecker` 重放。证明不依赖生成器正确性。
5. [PatchSieve](src/PatchSieve.lean) 复用 R102b 的分解证书，覆盖 4 至 1380 的所有偶数。

## 本地复核

在 Lean 4.36.0 和配套 Mathlib 环境中运行。也可在已配置的项目里用 `lake env bash 路径/check.sh`。

```sh
sha256sum -c SHA256SUMS
python3 -B audit.py
bash check.sh
```

[检查脚本](check.sh) 在临时目录重建并核对证明文件，按顺序严编和重放所有模块。R102 的未改动依赖沿用原重放记录，新增模块和复查的 PatchSieve 见 [本轮记录](logs/new.log)。[独立模拟](audit.py) 从 Lean 源码取表，对照四份文本表，验证 17 态目标文本，比较空带前 160000 步并核查两个边界实例。有限测试只作复核。完整署名与来源见 [NOTICE](NOTICE)。
