# R104 · 预写任意纸带也不能延长 Quick16 的 200 步前缀

参考机是 [NidoSen 的 Quick16](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415)。参考轨迹从全零带出发，每步只记录写入位和左右方向。比较机采用同一双向二符号模型，缺指令表示停机。比较时可以任意改表、重命名状态、改变状态序列，并任选一个时刻从当时的读头开始观察。比较机的初始纸带是任意函数 ℤ → Bool，支持集可以无限。

## 为什么 200 步恰好用尽空间

取参考机前 200 步构成的动作串 W。

* 能连续输出 W 的机器至少有 16 个工作状态。凡是 16 态机器，其 32 个表项中至多一个没有在这段时间内被读取。唯一可能漏掉的表项是完成 W 后读头即将查询的那一项。
* **有停机格的 16 态机器恰好用遍 31 条指令，第 201 次查询必定停机。** 第 201 步的输出完全自由，仍然不可能执行。保留全部 32 条指令时，若可以继续执行，则在这 201 步里每条指令都用到了。
* 两个空带实例给出边界。[near](near.txt) 精确复现 200 步。[branch](branch.txt) 复现前 199 步，随后写 0 向右、写 0 向左，直到完成 427 步才停机。第 200 步参考机写 1 向右。427 步见 R103b 及本包模拟，R104 的 [boundary](src/Boundary.lean) 只用前 201 步就能证明 199 步不足以强制停机。

证明入口为 [forced200 和 visits32](src/Forced.lean)、[needs16、visits31 和 uniqueHole](src/Capacity.lean)。若一条指令未被用到，可以将它删除而保留原轨迹。反过来，在缺项处随意填入合法指令，既有执行也不变。把这两个操作与“任何第 201 步都必须用满表”合起来，就得到 31 条指令及唯一缺口。

## 对官网任务的直接限制

[Site.lean](src/Site.lean) 中的 publicForm 按定义核对了[官方 16 态题](https://www.goldbach.tech/api/task?lemma=L-goldbach-tm-goldbach16-blank-search)的目标。设某个带缺项的候选机从全零带运行 k 步后，连续输出 W，允许对 W 统一交换 0 和 1 或镜像左右方向，也允许两者同时做。则它在完成 k+200 步时停机。题目要求存在一个不超过 2k+404 的偶数哥德巴赫反例。

[PatchSieve](src/PatchSieve.lean) 在 Lean 中给出了 4 到 1380 的全部偶数的分解。故满足时间界的候选机必须有 **k ≥ 489**。这只是必要条件，未主张 489 步可以做到。若 k ≤ 488，[criterion](src/Site.lean) 证明满足题目两条条件等价于机表没有缺项且强哥德巴赫猜想成立。有限校验只用于排除过早停机。

## 更长的轨迹需要改动多少次

[Quick16](table0.txt) 与 [Gate17](gate.txt) 从空带起步，共享前 2800 个动作，[realPrefix](src/Script.lean) 已核对中间所有间隔。以下时刻从 0 开始，取左闭右开区间。每段都允许比较机另选一套初态和整张纸带。

| 参考动作区间 | 长度 | 无需预留停机格的最少状态 | 至少留一个停机格的最少状态 |
|---|---:|---:|---:|
| [0,300) | 300 | 16 | 17 |
| [320,780) | 460 | 16 | 17 |
| [880,1690) | 810 | 16 | 17 |
| [1810,2800) | 990 | 16 | 17 |

[四段的精确界](src/Four.lean) 和 [allFour](src/Universal.lean) 逐段排除了缺项表。16 态机复现任意一段都必须在这一段实际读遍 32 个表项。Quick16 和 Gate17 给出相应上界。

因此，把共同的 2800 步改成任一带缺项的至多 16 态机能连续执行的动作串，至少要做 **4 次单动作编辑**。每次可插入、删除或替换一个写入位与方向组成的有序对。[atLeastFour](src/Universal.lean) 允许总长度改变。[robust](src/Symmetry.lean) 还允许三处间隔任意替换，四段分别选择符号交换和方向镜像。这里计量运行轨迹上的编辑，一条表项可能反复被执行。没有证明 4 次足够，也没有排除改变算法或提前分叉的 16 态机。

## 如何验证任意初带

1. [MotionTape](src/MotionTape.lean) 只保留写入后再读同一格的约束。对 W 额外查看相对起点 +3 和 −5 的两个首次读取位。+3 为 1 时不需要 −5 的值，总共三个分支。其余首次读取全部放开。[Next](src/Next.lean) 保留第 201 次读取但不指定该次写入、方向或后继。四个长区间则各选一个首次读取位分成两支，见 [MotionCase](src/MotionCase.lean) 和 [Witness](src/Witness.lean)。
2. 每支先找 14 个两两不可能处于同一状态的时刻。在之后至多 12 步内，相同的输入读数会迫使相同的状态产生矛盾输出。由 [MotionExclude](src/MotionExclude.lean) 可把这 14 个状态固定编号，再枚举剩下的状态归属。遇到相同状态与读数就合并后继，直到冲突或证明 32 个表项全有定义。
3. [certify.py](certify.py) 生成 11 个证书，共 1,251,497 个证明节点。短前缀占 456,626 个，四个长区间占 794,871 个。[MotionReader](src/MotionReader.lean) 和 [LiveReader](src/LiveReader.lean) 将证书译成引理应用，交由 Lean 内核检查。无需信任外部搜索器。

## 复核

使用 Lean 4.36.0、相应版本的 Mathlib、Python 3 和常用 Unix 命令。下面几条命令在本目录运行。也可以在 Mathlib 工程中执行 `lake env bash 路径/check.sh`。

```sh
sha256sum -c SHA256SUMS
python3 -B audit.py
bash check.sh
```

[检查脚本](check.sh) 在临时目录重建大约 25 MB 的证书，校验所有摘要和两个生成模块，再依次严格编译并用 leanchecker 重放。见 [34 个模块的记录](logs/check.log) 和 [独立模拟](logs/audit.log)。模拟从四张 Lean 表及文本表交叉读取数据，使用双栈纸带，核对样本、掩码、时刻对和间隔。来源见 [NOTICE](NOTICE)。
