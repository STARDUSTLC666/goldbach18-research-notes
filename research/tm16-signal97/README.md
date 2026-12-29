# 16 态空带机的反例信号和真停机限制

[官网 16 态空带搜索题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search) · [17 态验收源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/18907f35d5d7f9b31c3ae4941987166c03a012dc/lean/Conjectures/Goldbach/TmGoldbach17BlankSearch.lean) · [署名和来源](NOTICE)

**[这张 16 态表](table0.txt)从状态 0 和双向全零纸带启动。某个时刻 t 处于状态 15，且 t+2 时处于状态 0，当且仅当存在强哥德巴赫偶数反例。** 每次出现这个信号，都有一个反例 n 满足 4 ≤ n ≤ 2t+4。

机器的 32 个转移全部有定义，机器永不停机。信号由外部观察者识别。[正式目标题面](src/Task16.lean)要求遇到未定义指令才算停机。本研究没有给出该题的完整解答，也没有证明或否证强哥德巴赫猜想。

## 如何观察

令读头所在格的相对坐标为 0。以下两种方法对每个时刻 t 都给出相同答案。

| 所需信息 | 条件 |
|---|---|
| 同时读状态和两格纸带 | 状态为 15，当前格为 1，左邻格为 0 |
| 只读控制状态 | 时刻 t 为 15，时刻 t+2 为 0 |

[StateSignal.tapeFree 和 stateGoal](src/StateSignal.lean) 证明两种方法的等价性和全称结论。第二种方法到 t+2 才能确认，时间不等式仍用较早的 t。[Signal16.noSignalIff](src/Signal16.lean) 也给出全程没有信号当且仅当强哥德巴赫成立。

[机器定义](src/Maximum.lean)中的 `quotient16` 将 dukedomlyx 与 OpenAI Codex 的 17 态验收表中的 O 合并到 B，保留 O 以外的行并相应重编号。O 读 1 和 B 读 1 均为 1RB。原表唯一指向 O 的指令是 Q 读 1 后写 0 左移，故一旦原机下一步将停在 O0，在合并机上必能于这一步之前从 Q 和左邻格看到信号。反方向使用对两台机器的逐步模拟，直到原机首次停机。[Monitor](src/Monitor.lean) 证明原表相等、投影相容以及触发条件。

首次信号出现在 t，等价于原 17 态机恰在 t+1 停机。[readOutput](src/Signal16.lean) 证明，此时 16 态机在 t+1 的状态是 2，恰在 2 ≤ i < n 的格子上有 1。连续段长度加 2 即最小偶数反例 n，且 **n²+668 ≤ 4t**。这利用了 R96 对原机的[最小性](src/LeastOutput.lean)、[时间下界](src/RowClock.lean)和[带面解码](src/Decode17.lean)。不对后续信号的纸带形状作额外假定。

### 为什么直接删动作无效

[Slots](src/Slots.lean) 核对这 32 个状态与读入位的组合在时刻 0 到 189 全部出现过。[Pruning](src/Pruning.lean) 因而能对**任意非空删除集合**统一证明，若保留其余指令，至多执行 189 步就会停机，违反官网时间条件。

[Adjacent](src/Adjacent.lean) 进一步证明，这张表在任意时刻能出现的连续状态对，都会在前 190 步中出现。若把两次观察的间隔从两步缩成一步，则任何只依赖相邻状态对且满足时间条件的信号都永远不会出现。要让它同时满足存在反例就发信号，还需证明强哥德巴赫猜想本身。

## 真停机机表的精确限制

只固定已验收 17 态机从空带开始的写入位与移动方向。对照的 16 态机从状态 0 和空带开始，内部状态编号和计算方法均任意。以下约束是本研究选择的附加条件，官网没有要求复现这个开头。

* **193 步。** 附加至少一个未定义动作时，[全部表的分类](src/AllTables.lean) 证明只剩 [24 个代表](tables203.txt)，忽略状态重命名。[五组路径测试](src/Prefix203Distinct.lean) 证明它们两两不同。[独立逐表证明](src/Prefix203Compare.lean) 核对它们实际都能匹配 203 步。
* **204 步。** 只剩 4 张，都在这时停机。[stop204](src/Run16.lean) 也给出一份独立于 24 张分类的证明。[cap](src/Maximum.lean) 证明对最终会停机的表，能匹配的最长前缀恰好为 204 步。
* **官方时间条件。** 任何有相同前 193 步且会停机的 16 态机，停时只可能为 203、204、208、237、444。对 4 到 892 的偶数，[Lean 全部核对了素数分解](src/Prefix203Bounds.lean)。故上述机表均不满足时间条件。[Barrier.prefixIff](src/Barrier.lean) 证明若坚持匹配前 193 步，包括允许所有动作都有定义的情形，此限制版存在性与强哥德巴赫猜想等价。没有对任意算法给出 17 态下界。

[机表文件](tables203.txt) 每行一张，以 A 到 P 表示各状态，初态为 G。序号从 1 开始。Lean 中的 `normalized` 把起态改标为 0，所有跳转同步更新。

| 行号 | 从空带出发的结果 |
|---|---|
| 7、8、19、20 | 执行 203 步后停机 |
| 11、12、23、24 | 执行 204 步后停机 |
| 5、6、17、18 | 执行 208 步后停机 |
| 3、15 | 执行 237 步后停机 |
| 9、21 | 执行 444 步后停机 |
| 4、10、16、22 | 第 244 步起向右漂移 |
| 2、14 | 第 336 步起向右漂移 |
| 1、13 | 第 557 步起向右漂移 |

漂移的 8 张表每七步恢复绝对纸带，读头右移一格。左方保留的标记与读头距离持续增加。[永不重复证明](src/Prefix203Orbit.lean) 排除了早期已形成循环的情形。

## 复核与证书

使用 Lean 4.36.0 和匹配的 Mathlib。设置好 LEAN_PATH 后，在本目录运行下列命令。

~~~bash
sha256sum -c SHA256SUMS
bash check.sh
python3 -B audit.py
~~~

[check.sh](check.sh) 在独立目录用 Python 标准库生成两份证书，逐个核对[摘要](proofs.sha256)，然后严格编译 [32 个模块](order.txt) 并用 leanchecker 重放。[编译与重放记录](logs/check.log) · [证书生成记录](logs/generate.log) · [机表独立核对](logs/audit.log)。

证书先选定 14 个不能共用状态的时刻。其余时刻若与已知状态使用同一个编号且读入位相同，写入、方向和下一状态必须一致。生成器 [certificates.py](certificates.py) 枚举剩余可能。[Replay](src/Replay.lean) 和 [AtlasReplay](src/AtlasReplay.lean) 只负责构造 Lean 证明项，内核检查所有分支，生成器未被当作公理。193 步证书中两个剩余编号可以交换，得到 48 个标号方案，对应 24 张表。

另装有 python-sat 和 CaDiCaL 195 时可运行 `python3 -B Audit203.py`，得到[第二种枚举结果](logs/crosscheck.log)。这一检查独立于 Lean 证明。
