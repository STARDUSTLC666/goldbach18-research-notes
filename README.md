# Goldbach 18-State Turing Machine Research Notes (`L-goldbach-tm-goldbach18-behavior-challenge`)
---

## R107 · Quick16 的 231 步分类与反例时差

只记录空带的写入位和移动方向，允许候选机随意拆分、改接状态。[前 230 步恰好留下 9 张 16 态表，第 231 步后恰好 8 张](research/tm16-traces107/README.md)，按保持入口的重命名计。8 张表全部没有停机格。**“任何匹配前 231 步的 16 态表将永远保持相同动作”与强哥德巴赫猜想等价。** 这个等价式没有判定猜想。

其中 6 张表的动作始终相同。每遇到一个偶数反例，它们会省去 Quick16 的一次右移和一次左移。到第 k 行时，两者时差恰为之前反例数的两倍。[精确分类](research/tm16-traces107/src/Result107.lean) · [计数公式](research/tm16-traces107/src/Count107.lean) · [全部机表](research/tm16-traces107/tables.txt)

[16 态空带真停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)仍未解决。

---

## R106 · 只保留状态串，空带真停机至多 15 步

[定理、达界机与复核方法](research/tm16-control106/README.md)　Pair16 在 {7,9} 上留下 1,434 个控制状态。只要求 16 态表在某条纸带上复现这串状态并在末尾真停机，读写和方向都能变，甚至允许初始带上有无限多个 1。**同一张表换到全零带，从任意状态出发，若停机则至多 15 步。** 有具体表恰走 15 步。官网时间界会要求 34 以内出现反例，已在 Lean 中排除。

复现时少于 456 个标记，只剩 8 张表，换到空带后只能立即停或永不停。恰用 456 个标记已有不同运动路线。固定原来的 {7,9} 则恰有两张表，对每个 n ≥ 4 的双标记输入都能在同一步给出相同的单行答案。

另证 Quick16、R97、O→N 各自到 R105 九张表集合的最小距离都是 **4 格**，允许任意状态重命名。[改表距离](research/tm16-control106/src/Distance106.lean) · [15 步精确界](research/tm16-control106/src/Site106.lean) · [逐模块记录](research/tm16-control106/logs/modules.log)

[官网 16 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)仍未解决。以上空带限制只适用于保留这串状态及末尾停机事实的机器。

---

## R105 · 五段试除记录恰好锁定九张 16 态表

[单行试验与空带启动的精确界](research/tm16-infer105/README.md)　Pair16 对输入 11 执行 1,433 步后停机。仅保留五段里的 220 个读写和移动动作及最后一次缺项，不指定状态名。Lean 证明，能复现这些记录的 16 态表在重命名后恰好有 9 张，只在 D0、M0 两处有自由度。它们对任意 n≥4 的双标记输入都能给出单行结果。

**这九张表从任何空带初态出发，只要读头处或右侧有一个 1，整条带就只有这一个 1。** 若真停机，最多走 3 步，这个上界可达。保留五段记录的同时，还要从空带生成读头左右各有一个 1 的数对，恰需 17 态。上界使用 dukedomlyx 与 OpenAI Codex 已验收的机器。

[官网 16 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)未要求这些记录，仍未解决。[精确下界](research/tm16-infer105/src/Exact105.lean) · [空带不变量](research/tm16-infer105/src/NoSeed.lean) · [17 态对照](research/tm16-infer105/src/Compare17.lean) · [23 个模块的重放记录](research/tm16-infer105/logs/modules.log)

---

## R104 · 任意预写纸带的 200 步精确界和两类 16 态构造

**[Quick16 的 200 步精确界](research/tm16-forced104/README.md)**　只比较写入位和移动方向，允许候选机任选起始状态、起始时刻与整张初始纸带。若有停机格的至多 16 态机能连续复现 [NidoSen 的 Quick16](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415) 从空带出发的前 200 步，就必有 16 态，恰好用遍 31 条指令，下一次读取必撞上唯一缺项。匹配 199 步后仍能继续的表也已给出。Lean 已核对[官方网站的时间界](research/tm16-forced104/src/Site.lean)，满足该界的缺项表若在启动 k 步后接入这段动作，必有 k ≥ 489。该条件未断言 489 步足够。

另有四段独立的动作串各自要求用满 32 个表项。因此把 Quick16 与 Gate17 共享的前 2800 步改成任一至多 16 态缺项表能连续执行的轨迹，至少需插入、删除或替换 4 个单步动作。每段的符号交换和镜像可以各自选择。[编辑下界](research/tm16-forced104/src/Universal.lean) 只限制执行轨迹，未给出机表改动数下界。

| 研究方向 | Lean 结论 | 使用条件 |
|---|---|---|
| [跟踪控制状态](research/tm16-control104/README.md) | 186 步方向一致即迫使 16 态组成封闭子机。空带且固定状态名时，192 步确定恰好两张无限同步表 | 同一个参考状态每次都映到同一个候选状态，读写位可以改变 |
| [双标记判定](research/tm16-switch104/README.md) | 16 态总能停机并给出有无分解及有解时的最优素数对，15 态用二周期读出答案 | 对每个 n ≥ 4 预写两个 1 |
| [纸带计数与完整列表](research/tm16-ticks104/README.md) | 16 态对有序分解数 R 做 R ≤ k 检验。连续给出一组阈值可在停机带上留下全部有序分解 | 预写待查数和计数格，或一列这样的输入 |

**[16 态空带任务](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)仍未解决。** 上面的局部限制允许其他算法提前分叉，两类输入机也尚需自行生成查询。四个目录均附 Lean 4.36.0 源文件、检查脚本、逐模块重放记录和独立模拟。按目录合计 95 次模块重放，去重后 93 份 Lean 源码。有限测试只作交叉核验。[讨论稿](research/tm16-forced104/discussion.zh.md)

---

## R103b · Quick16 加一态可真停机，16 态必须在前 200 步内分叉

**[Gate17 与精确界限](research/tm17-quickgate103b/README.md)**　以 [NidoSen 的 Quick16](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415) 为起点，只把 P1 从 0LM 改为 0LQ，再加 Q0 停、Q1 取 1LG。新表从全零带启动，恰在首次报告反例时真停机，满足原 17 态官网 Lean 命题。若停机，从纸带可读出最小偶数反例。原 17 态题已有 dukedomlyx 与 OpenAI Codex 的验收解。

**对所有 16 态改表的局部限制**　从全零带出发，只比较每一步写入的位和移动方向，不限定状态如何编号。若复现 Quick16 前 200 步，且机表里至少有一个未定义动作，则必定恰在完成 200 步后停机，违反 [16 态任务](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search) 的时界。若还要能执行第 201 步，最多只可复现前 199 步。这两个极限都有具体表达到。

**16 态空带题仍开放。** 此限制只适用于保留指定前缀的机器。证明包含 64,839 个可重建的节点。详见 [第 200 步的结论](research/tm17-quickgate103b/src/Stop200.lean)、[199 步上限](research/tm17-quickgate103b/src/Live199.lean) 和 [17 态目标证明](research/tm17-quickgate103b/src/GateCertified.lean)。

---

## R103 · 16 态真停机计数与空带信号的五种读法

**[Count16](research/tm16-count103/README.md)**　任意 n≥4，只需预写 5 个 1，便可用 16 态机的真停机时间求出全部有序素数分解数。把最右的 1 从 n+10 移到 n+12，两个停时之差恰好是分解数的 50 倍。也能只跑一次，预写跨度为 O(n^(4/3))，步数为 O(n⁵)。例如 n=10，两个短输入的停时为 1698、1848，得到 (7,3)、(5,5)、(3,7) 三对。输入无需包含素数表。

**[Quick16](research/tm16-onewire103/README.md)**　沿用 [NidoSen 的机表](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415)。只看从全零带启动后的移动方向，就能按顺序解出全部偶数反例。模式 `RRLLRLLR` 的第 5 个动作为时刻 t，从 t+35 起连续右移的次数加 1 得到反例。读入位、写入位、重编号后的一个状态位、动作标签也各自足够。若只看同一时刻的完整状态和相对读头某个固定位置的一格纸带，就无法同步识别报告。

**[官网 16 态空带真停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)仍未解决。** Count16 要预写一个指定的 n，穷尽该行后总会停机。Quick16 能从空带持续搜索，检测信号需要外部观察者。两者都没有证明或否证强哥德巴赫猜想。

### 另外两项结果

* [EJ 的完整分类](research/tm16-ej103/README.md) 覆盖全部 16 个初态和任意有限预写带。原初态 C 总不停机，完整配置也从不重复。换初态后，若非负坐标上的 1 全在 [0,R) 内，所有可能停时的最优统一上界是 max(13,5R)。
* [11 态折半机](research/tm11-binary103/README.md) 能把一元输入转换成可唯一解码的二进制分段记录。只改两条指令，就能在输入长度为 2 的幂时且仅在此时真停机。在保留 19 条指定试除规则和相应输入输出约定的机器中，两项任务分别都恰需 11 态。

四个目录均可单独复核，附 Lean 4.36.0 源码、内核重放记录、有限模拟、校验和及署名。未改动的部分依赖沿用先前的重放记录。有限模拟只用于交叉检查。

---

## R102 · Quick16 会按序报告全部反例，固定候选列表的覆盖率趋于零

**[Quick16 全程证明](research/tm16-quickstream102/README.md)**　沿用 [NidoSen 的转移表](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415)。从全零带出发，假如存在反例，每个反例都会按递增顺序被报告，恰好一次。信号后机器会恢复下一行。无论猜想真假，完整配置都不重复。原表的 32 个动作全部有定义。删掉任意非空一组动作而不改写其余动作，会在 185 步内误停，违反官网的反例大小限制。

**[两张近似候选的空带误停](research/tm16-patches102/README.md)**　对 Quick16 最多改写两格并删掉一条动作，有限搜索中有两张候选通过了前六项局部诊断。Lean 证明它们在相应的五个起态上都过早停机，另有 4 至 1380 全部偶数的分解证书。搜索计数由 C++ 程序给出。

**[固定候选数的密度定理](research/tm16-density102/README.md)**　令 p 为不超过 n−2 的最大素数。每个 p 对应至多 R 个左加数，每项不超过 p。即使允许右加数小于等于任意固定 B 时直接放行，能放行或命中素数右加数的行在任意足够长的偶数区间内占比也趋于零。长度门槛对所有选表方法和起点统一。结论还覆盖连续任意固定行数的窗口。仅用部分候选失败不能推出该偶数没有分解。

* [EJ 的回退与修补限制](research/tm16-ej102/README.md) 将 [Relestic 的返回分析](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20878203) 推广到任意标准分拆和任意有限左侧历史。偶数行最终在 10 到 98 之间反复，奇数行最终在 5 到 11 之间反复。旧数据不断增长，完整配置从不重复。
* [Verify11](research/tm11-verify102/README.md) 连续验证预写的数列，在首个合数处真停机。每数只需一个标记，每次检验结束时全带复原。用于哥德巴赫时，候选须由外部提供。
* [11 态精确下界](research/tm11-minimum102/README.md) 保留 19 条试除等式并允许任选六个编码位，从规定入口判断合数并据此真停机，恰需 11 态。这个结论没有排除其他结构的 16 态机。

**[官网 16 态空带真停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search) 仍未解决。** 上述六份研究包均附 Lean 4.36.0 源码、内核重放记录和独立复核程序。

---

## R101 · 两个标记能检查单个数，任意有界补零都无法修复直接拼接

**[Pair16](research/tm16-pair101/README.md)** 对任意 n≥5，在位置 n−4 和 n−2 各写一个 1，其余为 0。16 态机从状态 0、原点启动，恰在 n 没有双素分解时遇到未定义指令。成功时留下首项最大、次项最小的一对素数。若 n−1 为合数，只在 n−3 放一个 1 即可。

**新的换行限制**　第一行 n 是偶数，两行都至少为 6，中间补 g 个 0。第二行记作 m。[twoRows](research/tm16-pair101/src/PairConsecutive.lean) 证明整机停机当且仅当 n 无分解或 m−2+g 非素。对于任意补零上限 B，存在任意大的相邻偶数 p+3 与 p+5，其中 p 是素数。两者都有分解，却对所有 0≤g≤B 误停。这个限制仅针对本表和这种拼接。证明见 [consecutive](research/tm16-pair101/src/PairConsecutive.lean) 与 [badGaps](research/tm16-pair101/src/PairPadding.lean)。

**[官网 16 态空带搜索题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)仍未解决。** 从全零带启动，Pair16 和 Three16 都会向右漂移。这里的定理不证明强哥德巴赫猜想。

### 其他结果

* [Three16 连续检验](research/tm16-three101/README.md) 将 k 行输入的预写标记从 5k 降到 3k+1。对指定的无限偶数输入带，停机等价于存在反例。单向写入且无回读时，16 态控制器至多写对该编码的前 27 位。
* [六态一元除法机](research/tm6-slide101/README.md) 从预写输入计算商与余数，有精确步数公式。加两态可任选整除或不整除时停机。回绕会占用右侧空白，还需要解决与搜索过程的衔接。
* [任意起始带的轨迹下界](research/tm16-windows101/README.md) 对 R100 空带轨迹中六段互不相交的动作，逐段复现都恰需 17 态。对其中一个片段向前扩展四步所得的 [903,1065) 区间，若要求至少一项指令未定义，最少须 18 态。下界允许任选起始状态和纸带，只限制复现给定动作的机器。

各目录均提供 Lean 4.36.0 源码、严格编译及内核重放记录、独立复核脚本和来源说明。有限模拟只用于交叉检查。

---

## R100 · 16 态保留停机格能复现到哪一步

**对本次构造的空带轨迹，16 态且至少有一个未定义指令时，最多可复现前 120 步的写入和移动。17 态在同样条件下，最多复现 173 步。** 两个长度都有机表达到。Lean 还证明，凡是能再匹配一步的同规模机表，在这段运行中就已经读遍了全部 32 或 34 条指令。候选可以完全重写机表、改状态名和初态。

[构造和证明说明](research/tm16-flip100/README.md) · [16 态界](research/tm16-flip100/src/Cutoff16.lean) · [17 态界及三张短前缀机表](research/tm16-flip100/src/Boundary.lean) · [全部指令的实际访问](research/tm16-flip100/src/UseAll.lean) · [内核重放](research/tm16-flip100/logs/check.log)

**轨迹来自一张新的 18 态真停机表。** 在 R99 的 16 态搜索中改动试除标记和启动，加入两态，利用连续 1 的奇偶性和结束处的下一格区分换行与耗尽。全零双向带、初态 0，机器停机当且仅当有偶数哥德巴赫反例。若执行 t 步后停机，纸带上恰有连续 n−1 个 1，n 是最小反例，且 n²+948 ≤ 4t。[停机等价](research/tm16-flip100/src/FinGate.lean) · [最小反例与时间界](research/tm16-flip100/src/LeastGate.lean)

[官网 16 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)仍要求至多 16 个工作态和真正的缺指令停机。当前构造超出两态。保留停机格且能执行 121 步的 16 态方案必须在前 121 步中改变写入或移动。这个限制只针对这条具体轨迹。一般的 16 态问题和强哥德巴赫猜想仍未解决。已验收的 [17 态工作](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/18907f35d5d7f9b31c3ae4941987166c03a012dc)来自 dukedomlyx 与 OpenAI Codex。

**与官网原题的关系**　[PublicLimit](research/tm16-flip100/src/PublicLimit.lean) 逐项对齐了官网命题。若额外规定保留这张表前 k 步的写位和移动，且 121 ≤ k ≤ 126，受限题就等价于强哥德巴赫猜想。满足前缀的 16 态表只能是全部指令都有定义的表，永不停机。反过来，若已知猜想成立，一张匹配 126 步的全定义表即可作证。官网没有规定轨迹。

### 三项并行结果

* [R99 只看状态的判据](research/tm16-word100/README.md)　外部观察者只需记住最近 9 个状态和两个布尔值。首次匹配 `MOP.{6}(PP)+Q` 时，末段 P 的个数等于最小反例。原 16 态表本身始终运行。
* [保留 31 条动作的读回方案](research/tm20-gate100/README.md)　固定两步停机、五步恢复的协议及 (4,4) 入口后，20 态可实现，19 态无法启动到该入口。这说明为何要调整 R99 的其他动作。
* [从验收表删去 M 的局部测试](research/tm16-splice100/README.md)　固定其余动作和窗口，允许五格任意改写，仍无法同时完成四个指定动作。另有四格排除证明，六格扩展仅为程序枚举。

---

## R99 补充 · 两格信号的第四次匹配直接给出最小反例

**无需改动 R99 的 16 态表。** 从全零带起，在状态 15 只看当前格为 1、右侧第 2 格为 0。前三次匹配恰好在第 11、24、83 步。Lean 证明第四次匹配出现当且仅当存在偶数哥德巴赫反例。届时纸带上连续 1 的个数就是最小反例。

也可以从第 84 步开始观察，第一次匹配就报告。在两格偏移均不小于 −866、启用后无记忆、要求识别所有 n ≥ 868 标准输出且不提前报告的条件下，84 是最早安全启用时刻。**计数或延迟均由外部观察者承担，机器本身仍永不停机，未完成官网真停机题。**

[完整说明](research/tm16-delay99/README.md) · [第四次匹配与最早启用时间](research/tm16-delay99/src/Exact84.lean) · [首个输出](research/tm16-delay99/src/Delay84.lean) · [内核重放](research/tm16-delay99/logs/check.log)

---

## R99 · 16 态空带机在一个时刻读三格，第一次信号直接写出最小反例

> [!IMPORTANT]
> **[官网 16 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)仍要求真停机。** 这张表保留了全部 32 项转移，Lean 证明它永不停机。这里验证的是外部识别信号的等价式。这份结果未解决官网题目或强哥德巴赫猜想。

[说明与转移表](research/tm16-local99/README.md) · [16 态定理](research/tm16-local99/src/Numbered.lean) · [首次输出](research/tm16-local99/src/Unary.lean) · [两格下界](research/tm16-local99/src/Locality.lean) · [内核重放](research/tm16-local99/logs/check.log)

**识别方法**　从全零双向带、状态 0 出发。在状态 15，若左侧第 4 格、当前格、右侧第 2 格依次为 1、1、0，就出现信号。Lean 证明，信号出现当且仅当存在偶数哥德巴赫反例。第一次出现时，全带恰有连续 n 个 1，n 是最小反例，读头落在倒数第二个 1 上。此时已执行 t 步，且 n²+908 ≤ 4t。

**改动与证明**　基于 dukedomlyx 与 OpenAI Codex 的 [17 态验收工作](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/18907f35d5d7f9b31c3ae4941987166c03a012dc)，沿用 R98 的奇数辅助搜索，只把 M0 从 0RN 改成 0RO。第 236 步到达 (4,4)。之后从 (n−4,4) 开始每一行，交换两个素数即可覆盖省去的端点。正常换行留下的两枚标记，使右侧第 2 格足以区分两类耗尽。

**两格的局限**　仅看当前状态和两个读数，且没有时钟和记忆时，即使第二个位置可依第一次读数选择，只要两次都不越过左侧第 866 格，能认出第一次真信号的观察者必然更早误报。向右的距离不限。这个下界不限制多步改写。另有[精确删除界](research/tm16-local99/src/Prune.lean)，任选空带初态，仅删指令时若停机就至多执行 165 步。

三条配套研究均附 Lean 源码与重放记录。

* [16 态回退约束](research/tm16-interface99/README.md)给出一组局部条件，允许重写其他动作时唯一可能的空格是 M0。若仍要用 M0，就至少需要 17 态才能留出空格。
* [九态试除器](research/tm9-divisor99/README.md)用状态间隔读出最大真因数。它需要预置输入。保留指定方程且要有可达的停机出口时至少需要十态。
* [19 态真停机对照](research/tm19-parity99/README.md)在 R98 上添加三个状态，把奇偶判别接入机器。两个局部下界说明指定单向扫描接口为何需要三个新态。已知的 17 态解采用其他设计。

---

## R98 · 16 态全零带机用奇数和换行，连续 B 的个数给出最小反例

> [!IMPORTANT]
> [官网 16 态空带搜索](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)要求遇到未定义指令而停机。**这张新表能够传出可验证的反例信号，32 条指令全部有定义，机器本身永不停机。** 本轮仍未达到官网真停机要求，也未解决强哥德巴赫猜想。

[新表与换行原理](research/tm16-odd98/README.md) · [Fin 16 形式化](research/tm16-odd98/src/Numbered.lean) · [最小反例证明](research/tm16-odd98/src/Readout.lean) · [Lean 内核重放](research/tm16-odd98/logs/check.log)

**反例怎样读。** 新表从状态 0 和双向全零带出发。存在一段连续状态 M、N、N、正偶数个 B、M，当且仅当存在偶数哥德巴赫反例。M、N、B 的编号分别为 11、12、2。第一次出现这段状态时，若开头的 M 出现在第 t 步，B 的个数为 b，则最小反例 n=b+2，且 n²+9044≤4t。

**为什么能换行。** 从 dukedomlyx 与 OpenAI Codex 的 [17 态验收表](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/18907f35d5d7f9b31c3ae4941987166c03a012dc)出发，去掉 C，改写计数器回绕和素数出口。一对奇素数 p+q=n 触发总和为 n−1 的辅助搜索。搜索时两边都不可能取 2，所以必然耗尽。回收纸带上的两个 1 后，机器从 (n−1,3) 开始下一行。[Lean 证明](research/tm16-odd98/src/Odd.lean) 适用于任意大小的输入。第 1,566 步到达 (7,3)，第 2,286 步到达 (9,3)。

**对真停机设计的限制。** 新表任选空带初态、任删指令且不改写其余指令，只要会停，就[至多执行 284 步](research/tm16-odd98/src/Prune.lean)。从 D 起步只删 D1 恰好达界，违反官网时间条件。该结论不限制重新设计的机器。

同期还验证了三组局部结论。各项都带有额外假设。

* [保留右试除入口和回退图](research/tm16-core98/README.md)时，即使把 C 与 M 合并，指定接口仍恰好需要 17 态。新表改了 M0，换行用到了另一种回绕方式。
* [四格回退实验](research/tm16-window98/README.md)说明某类局部设计无法留出停机格，放宽 P1 后得到九种额外的回退方法。
* [R97 机表的 11 段返回](research/tm16-gate98/README.md)在规定步数内完成，允许任删指令并另改至多一条时，仅有三张全定义表通过。独立程序把搜索扩展到另改四条。两改至四改的枚举未做 Lean 穷尽性证明。

---

## R97 · 16 态全零带反例信号，以及复用 17 态解开头的限制

> [!IMPORTANT]
> **[官网 16 态空带搜索题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)要求机器遇到未定义指令而停机。** R97 证明了反例信号的等价性。这张表的 32 项转移都有定义，机器永不停机。要用它证明官网目标，还得独立证明强哥德巴赫猜想。这里没有解决这两个问题。

[16 态表与复核说明](research/tm16-signal97/README.md) · [官网目标](research/tm16-signal97/src/Task16.lean) · [信号定理](research/tm16-signal97/src/StateSignal.lean) · [193 步限制](research/tm16-signal97/src/Barrier.lean) · [Lean 内核重放记录](research/tm16-signal97/logs/check.log)

**只看两次状态。** 在 dukedomlyx 与 OpenAI Codex 的 [17 态验收表](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/18907f35d5d7f9b31c3ae4941987166c03a012dc)上，把 O 合并进 B。从状态 0 和双向全零带出发，存在时刻 t 使状态为 15、两步后为 0，当且仅当存在偶数哥德巴赫反例。若首次出现这个信号，t+1 时带上的 1 连成一段，段长加 2 就是最小反例 n，且 n² + 668 ≤ 4t。外部观察者只看这两次状态便可识别信号。

**直接删指令为什么不行。** 这张表的 32 项转移在前 190 步全部执行过。[删去任意非空的一组指令](research/tm16-signal97/src/Pruning.lean)并保持其余指令不动，机器都会过早停机，违反官网对反例大小的要求。

**换一张表能保留多少步。** 若要求有未定义指令，且前 193 步的写入位和移动方向与验收表相同，忽略状态改名后恰有 [24 张表](research/tm16-signal97/tables203.txt)。其中 16 张在 203 至 444 步之间过早停机，另 8 张向右漂移，永不停机。在会停机的机表中，[最长可匹配 204 步](research/tm16-signal97/src/Maximum.lean)。若坚持前 193 步一致，满足官网目标的机器存在性就等价于强哥德巴赫猜想。官网允许改变这些步骤，结论只限制这一类设计。

**两条独立的压缩研究。** 保留原试除核心的 20 项方程，最少需要 [10 态](research/tm16-core97/README.md)。再要求 C 读 w 时左移或停机，最少需要 11 态。另一条路线合并 C 和 M，允许改变 D0 和两个编码位，[260 张表](research/tm16-merge97/README.md)中没有一张能同时保留原来的右试除入口和换行条件。

---

## R96 · 17 态空带真停机题已验收，最小反例的读法与二次时间界

> [!IMPORTANT]
> **[官网 17 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search) 已由 dukedomlyx 与 OpenAI Codex 解出。** [验收源码开头](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/18907f35d5d7f9b31c3ae4941987166c03a012dc/lean/Conjectures/Goldbach/TmGoldbach17BlankSearch.lean#L4-L22) 明确引用了本仓库 R85–R89 的 Next17、Queue16、Ribbon14 和 Cut 作为思路来源。机表和完整验收证明归原作者。**强哥德巴赫猜想本身仍未解决。**

[正式提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/18907f35d5d7f9b31c3ae4941987166c03a012dc) · [复核与新增证明](research/tm17-accepted96/README.md) · [停机配置解码](research/tm17-accepted96/src/Decode17.lean) · [内核重放](research/tm17-accepted96/logs/check.log)

**验收表**从全零带 C 态（编号 0）出发，第 177 步到达 (6,2)。两项都为素数时复用模 2 计数器，从 (p,q) 到达 (p+q,2)，因此下一行又能从头搜索。穷尽时触发唯一缺省动作 O0。官方证明得到停机当且仅当存在偶数反例，且停机时刻 t 保证存在反例 n ≤ 2t+4。

**本仓库新增推论**针对这张验收表。Lean 证明若停机，状态为 O，按读头为原点，恰好第 2 到第 n−1 格有 1。连续段长度加 2 给出最小偶数反例 n。每个实际检查的偶数 m 在行首就需至少 m−1 步才能换行或到达失败配置，累加得到 **n² + 672 ≤ 4t**。反过来，任何 n ≥ 4 是最小偶数反例，当且仅当轨迹出现相应的输出配置。

### 同期独立研究

| 方向 | 结论 |
|---|---|
| [Solo17 空带启动](research/tm17-launch96/README.md) | 允许原表永久改至多一个动作，任意空带初态。到达第 6 行最快 32 步，但该改法永远进不了第 8 行。要求随后还到达更高偶数行时，最早在第 68 步到第 6 行。唯一达界表在第 188 步到第 8 行，随后误报。 |
| [Solo17 单标记轨迹](research/tm17-launch96/src/SoloInterval.lean) | 若 d、e 为偶数且 2 ≤ d ≤ e，分别从 D 态在左距 d 和 e 处各预写一个 1，两条运行的相对配置集合相交，当且仅当区间 [d+4,e+4) 中每个偶数都能写成两素数之和。 |
| [Fold17 六格约束](research/tm17-gate96/README.md) | 允许改写六个控制动作，即使不用保持原轨迹，保留两项指定的接缝与启动功能仍迫使六个动作全部有定义。 |
| [Rung17 长轨迹](research/tm17-rung96/README.md) | 三标记起步，连续换行 1,024 次后在 53,254 误停。遗漏 23+53,231 表明局部换行需要同时保证下一行的完整搜索范围。 |
| [Solo17 局部改表实验](research/tm17-localcut96/README.md) | 两格改动用程序与手工递推，三格和四格改动只作有界测试。这份实验附录未形式化。 |

四个形式化包共有 51 条逐模块检查记录。下方各轮对任务状态的描述保留当时的进度。

---

## R94 重点成果 · Fold17 的全零带判据与 Shift17 的直接换行

> [!IMPORTANT]
> **[Fold17](research/tm17-absolute94/README.md) 从状态 0、全零带启动。包括绝对读头坐标在内的完整配置永不重复，当且仅当强哥德巴赫成立。** [Shift17](research/tm17-shift94/README.md) 用另一张固定 17 态表，从两个预写标记出发，每次成功都回到下一行的第一个候选。下方另列 R90 的 Relay17。
>
> **[Fold17 总定理](research/tm17-absolute94/src/FoldPublic.lean) · [机表](research/tm17-absolute94/table.txt) · [绝对坐标证明](research/tm17-absolute94/src/FoldAbsolute.lean) · [内核重放](research/tm17-absolute94/logs/check.log)**

### Fold17 如何报告最小反例

对 R75 的同一张表，现已用 Lean 证明，对任意两个时刻，按读头相对位置和按绝对坐标比较整带，重复判定完全一致。若第 i 步与第 j 步配置相同且 i<j，则从 i 起进入最小周期为 2 的循环，最小偶数反例 n 满足 **4≤n≤i+1**。在 B 读 0 且左邻为 1 时，严格右侧连续的 1 有 n−1 个。

### Shift17 如何直接换行

只在坐标 −12 和 −11 写 1，从原点 O 态出发，576 步到达 (7,3)。若 p 和 q 都是素数且 p+q=n 为偶数，则直接转到 **(n−1,3)**，正好从右数 3 开始搜索 n+2。左数为合数时左减一、右加一。左素右合时左减二、右加二。左数降到 1 时进入两步循环。[两标记等价定理](research/tm17-shift94/src/ShiftSeed.lean) · [整行搜索](research/tm17-shift94/src/ShiftRow.lean) · [具体转移表](research/tm17-shift94/table.txt)

[34 项首次读取证明](research/tm17-slots94/README.md)表明，两个标记启动时，前 33 项已在第 921 步读齐。第 11,880,366 步才第一次用到 E0，当时正在检查 89+9。删除它会在有解的第 98 行误停。结论仅涉及这张表和这段轨迹。

### 真停机分支

[Spool17](research/tm17-spool94/README.md) 对输入 n 在 3−n 和 +2 写入两个 1。对每个上界 N，在 4 到 N 的偶数输入中至少有一个会真停机，当且仅当该区间存在反例。两者的最小值相同。换 n 需要移动标记。

**适用范围**　Fold17 和 Shift17 全部动作都有定义，Spool17 需要逐个给定输入。[官网 17 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)要求一次全零带运行，在存在反例时遇到未定义动作而停机。此项仍开放。以上等价定理没有证明强哥德巴赫猜想。


---

## R90 重点成果 · Relay17 双标记哥德巴赫搜索

> [!IMPORTANT]
> **固定一张 17 态二符号表，完整配置永不重复，当且仅当强哥德巴赫猜想成立。**
>
> 初态 0，读头在原点，双向带只在 +9、+10 写 1。若第 t 步与某个更早时刻配置相同，必有偶数反例满足 **4≤n<t**。配置包括状态和以读头为原点的整条纸带。
>
> **[主定理 twoMarkResult](research/tm17-relay90/src/RelayResult.lean) · [转移表](research/tm17-relay90/table.txt) · [证明导读与复核](research/tm17-relay90/README.md) · [内核重放](research/tm17-relay90/logs/check.log)**

**结论范围**　这证明了二者等价。强哥德巴赫猜想仍未证明。[官网 17 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)要求全零带起步和遇到反例真停机。Relay17 需要预写输入，34 条转移全部有定义，整行无解时进入循环。尚未交卷。

### 这张表的新做法

* **399 步进入 (7,3)**。[启动定理](research/tm17-relay90/src/RelaySeed.lean) 从状态 0 的两个相邻标记出发，随后自行搜索 10、12、14 等偶数。4、6、8 已单独给出分解。[两标记下界](research/tm17-relay90/src/RelaySparse.lean) 允许任意初态和时间。固定这张表，至多一个标记无法进入任何 p≥1 的标准数对入口。
* **三段换行**。任一侧为合数时转到 (p−2,q+2)。两侧为素数时，令 n=p+q、c 为小于 p 的奇素数个数。机器在带上[自行计数再合并](research/tm17-relay90/src/RelayTriple.lean)，从 (n−1−2c, 3+2c) 开始搜索 n+2。[模 210 估计](research/tm17-relay90/src/RestartWheel.lean)与[覆盖证明](research/tm17-relay90/src/RestartCover.lean)保证若新行有解，就不会跳过所有分解。
* **按纸带上 1 的数量限制重复时间**。[RelayTwo](research/tm17-relay90/src/RelayTwo.lean) 证明每个已到达的 n 行入口都有 n+2 个 1。若第 t 步重复，则此后所有配置都曾在 t 之前出现，至多有 t+1 个 1。由逐行推进得到 n<t 的反例。
* **独立复算**。[模拟记录](research/tm17-relay90/logs/audit.log)中第 98 行从 (65,33) 出发找到 61+37，第 19,367,589 步进入 102 行。有限模拟用于复查带形和时刻。

仓库 R85 的 Next17 已有另一张单标记等价机。Relay17 的主要进展在于三段换行、动态起点的全称覆盖证明，以及对固定表进入指定带形所需标记数的精确下界。

### 同期独立构造

| 机器 | 经 Lean 验证的结果 |
|---|---|
| [Pivot17](research/tm17-pivot/README.md) | 三个标记在 −9、−8、−5，39 步进入第 6 行。此后用双块合并换行。强哥德巴赫等价于轨迹永不重复，也等价于任意晚仍会访问 D。若有反例，最小反例处进入最小周期为 2 的循环 |
| [Reverse17](research/tm17-reverse/README.md) | 任意 n≥4，从四个标记经 3n+5 步进入 (n−2,2)。无分解时真停，有分解时保留左项最大的解后右漂。每次判定一个预写输入 |

以上三包共 57 条 Lean 4.36.0 模块重放记录，去重后 45 个模块。附独立复算、日志、来源及校验清单。
---

## R95 · Solo17 单标记启动与两张表的精确循环时间

> **[Solo17](research/tm17-solo95/README.md) 只在 −2 写一个 1，从 D 态、原点起步，14 步到达 (2,2)，77 步到达 (3,3)。完整配置永不重复当且仅当强哥德巴赫成立。** [最少标记证明](research/tm17-solo95/src/SoloMinimum.lean) 排除了同一张表从任意初态的全零带进入标准数对的可能。
>
> [转移表](research/tm17-solo95/solo.txt) · [主定理](research/tm17-solo95/src/SoloSpec.lean) · [时间公式](research/tm17-solo95/src/SoloTimer.lean) · [复核日志](research/tm17-solo95/logs/clock-check.log)

若存在最小反例 n，可由 n 精确计算两张表各自进入循环的时刻 T。第一次观测到重复发生在 T+2。对任意 i<j，配置相同当且仅当 i≥T 且 j−i 为偶数。若没有反例，整个运行中不存在这样的 i、j。

| 固定机表 | 由重复时刻 i 推得的最小反例上界 |
|---|---|
| [Shift17 两标记版](research/tm17-solo95/src/ShiftExact.lean) | n⁴+4n²+14944 ≤ 32i |
| [Solo17 单标记版](research/tm17-solo95/src/SoloExact.lean) | n⁴+4n²+14272 ≤ 32i |

[计时工具及复核方法](research/tm17-solo95/README.md)可比较两张表到达相同候选的时间。两台机器对所有输入都不停机。这里的结果不解决[现行空带真停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)，也没有判定猜想。

基于上方已验证的 **Fold17 全零带绝对配置判据**，已向网站仓库提交[配套题建议 #15891](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/15891)，提议保留原停机要求，另设循环题。


---

## R93 · 真正会停的 17 态机最多保留 1,024 步

> [!IMPORTANT]
> **给定讨论区的参考轨迹，只比较写入位和移动方向。任何最终会从全零带停机的 17 态二符号表，最多连续匹配开头的 1,024 步。** [达界表](research/tm17-trace93/stop0.txt) 在执行 1,024 步后读到停机格。
>
> 更早的限制已经足够。只要前 **207 步**一致，若机器会停，停机时刻就只能是 1,024。此时[官网时间条件](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)要求存在不超过 2,052 的偶数反例。[有限素数对证书](research/tm17-trace93/src/TraceBound.lean)排除了这个可能。
>
> [主定理与官网约束](research/tm17-trace93/src/TraceReference.lean) · [证明导读](research/tm17-trace93/README.md) · [内核重放](research/tm17-trace93/logs/check.log)

### 停机格能不能到达

[cyanseek 在 #15484 的回复](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20861599)给出保留空格并匹配 1,025 步的 `alt` 表。[不变量证明](research/tm17-trace93/src/Shortcut.lean)说明它从空带永远读不到那个格子。即使任意预写纸带，从 A 态出发也不会停机。

沿用该回复的代表时刻思路，[207 步分类](research/tm17-trace93/src/TraceRun.lean)证明，保留至少一个停机格时，按状态重命名只剩两种表。一个恰在 1,024 步后停机，另一个就是 `alt`。这里的 207 是充分长度，尚未证明最短。

**若在官网目标上附加“保持前 207 步”的限制，得到的命题与强哥德巴赫猜想等价。** 官网允许改变轨迹，无此附加限制的原题仍未解决。

### 改变轨迹后的构造

| 机表与输入 | 已经证明 | 还缺什么 |
|---|---|---|
| [Braid16 与 Braid17](research/tm17-braid93/README.md) | 六态控制器。17 态版从空带进入第 22、36、50 行并找到分解 | 缺少连续偶数的覆盖与正确停机 |
| [Braid17 的 Q0 改为 1RD](research/tm17-cross93/README.md) | 从空带运行到 (30,14)，依次检查 18 对，四次从右合数回退，最后找到 13+31 | 跳过 41+3 等候选，全表没有停机格 |
| [Duo17](research/tm17-duo93/README.md) | 两个相邻标记启动，第 98 行两次右合数回退后找到 79+19，再完成第 100 行。另有 110 行连续成功的证明 | 两标记输入最终都会进入两步环 |
| [Twig16 与 Wake17](research/tm17-wake93/README.md) | 16 态可保留任意深度的分块。17 态空带每 45 步试除一次 3，预写单个标记可触发换行或真停机 | 空带不会自行触发，分块可能漏解 |

五个目录共 73 条 Lean 4.36.0 内核重放记录，去重后 53 个模块。独立模拟只核对有限样例。

---

## R92 · Orbit17 空带版的精确覆盖范围和回退上界

> [!IMPORTANT]
> **[Orbit17（R92 空带版）](research/tm17-orbit92/README.md) 用固定 17 态二符号表，从状态 0 和双向全零纸带自主启动。** 对任意偶数 n≥6，机器曾进入总和为 n 的标准双素数对，当且仅当 **n<98**。这一结论覆盖整条无限轨迹。
>
> [状态 0 机表](research/tm17-orbit92/table0.txt) · [覆盖定理 sharp](research/tm17-orbit92/src/OrbitLimit.lean) · [轨迹 fromBlank](research/tm17-orbit92/src/OrbitResult.lean) · [回退上界](research/tm17-orbit92/src/OrbitFrontier.lean)

机器第 153 步进入 (3,3)，从 6 到 96 共完成 46 次升行。第 98 行遇到 (89,9) 后，回退成 (98,0)，再到 (97,1)，第 12,209,236 步起永久右移。98 有分解 79+19。全表 34 格都有动作，**这张表仍未实现[官网目标](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)中的完整搜索和反例真停机**。

### 三格回退的限制

R88 的 Turn17 也到过第 98 行。这次给出另一种固定启动、任意偶数行开始的[最终行为分类](research/tm17-orbit92/src/OrbitEnd.lean)，并把一种修复思路能做到的程度算到了精确值。

只改 Orbit 原编号 D1、E0、E1 三格，允许每格选任一指令或停机。让同一张改表从原轨迹第 12 行左数 9 和第 98 行右数 9 的试除出口分别运行。观察首次回到 B 读 0 时，读头右边有多少个连续的 1。正常回退至少需要 5 和 11 个。

| 一边的要求 | 另一边的最优值 |
|---|---|
| 第 12 行至少 5 个 | 第 98 行最多 6 个 |
| 第 98 行至少 11 个 | 第 12 行最多 4 个 |

[两组达界表](research/tm17-orbit92/src/OrbitExamples.lean)和[排除证明](research/tm17-orbit92/src/OrbitBlock.lean)覆盖 328,509 种取值，无时间或纸带范围上限。[单侧重复判据](research/tm17-orbit92/src/OrbitDrift.lean)可在不同位置识别可无限延续的移动。结论限于这三个表项和首次返回接口，其他控制器仍可尝试。

### 两条独立路线

* [Weave17](research/tm17-weave/README.md) 从空带进入 (6,4)，回退至 (5,5) 并识别双素数。之后跳到和为 15 的一行。另一张留空 Q0 的表从预写偶数行首真正停机，当且仅当该行有解。
* [Nest17](research/tm17-nest/README.md) 由一枚预写标记启动。改变标记位置可以保存任意多段素数记录。右合数会触发递归分块，某些输入在仍有解的行误停。

三个目录共 53 条 Lean 4.36.0 内核重放记录，去重后 41 个模块。附独立 Python 复算、来源及校验清单。

---

## R91 · Relay17 的空带启动边界与试除状态数

**固定表从空带自主启动并在反例处真停机，仍是[官网 17 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)的缺口。** 本轮把 R90 的两个预写标记换成了一次定时外部操作，同时证明了永久修改一个表项的局限。

### 第 11 步只改一次跳转

从全零带、A 态启动，在第 11 步把 A0 的下一状态从 A 改为 D，写入和方向保持原样。此后恢复原表。第 11 步结束时的完整配置与 R90 双标记轨迹在同一时刻的配置相同。第 399 步到达 (7,3)。[Pulse.oneRedirect](research/tm17-pulse91/src/SparkSignal.lean) 证明，包含这次外部干预的整条轨迹永不重复，当且仅当强哥德巴赫猜想成立。若时刻 t 发生重复，则有 4≤n<t 的偶数反例。轨迹始终有下一步动作。

若要求固定转移表，[SparkStatic](research/tm17-pulse91/src/SparkStatic.lean) 证明从 A 空带起步，永久修改 Relay17 至多一个表项，任意时刻都到不了标准 P 入口。改两个表项可在第 37 步到达 (2,2)，但接着在第 53 步到达 (1,4)，最终仅增长单块。**两处修改足够到达入口，尚未保留搜索。** [完整说明及复核](research/tm17-pulse91/README.md)

**任意固定 17 态表逐步复现这条轨迹的上限恰为 43 步。** [PulseTrace.exactPrefix](research/tm17-pulse91/src/PulseTrace.lean) 给出 43 步的具体表，并证明第 44 步会要求至少 18 个状态。这里只要求逐步写入和移动方向相同，无需指定状态对应。方法受 [cyanseek 的讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20860282) 启发。改变早期动作后再会合仍有可能。

### 三项可独立复用的结果

| 研究对象 | Lean 所证结论 |
|---|---|
| [判素器的工作状态下界](research/tm17-probe/README.md) | 固定 Relay 的 13 条内部转移、输入编码、工作段和首次出口读位后，恰需 10 个工作状态，另计出口。9 个工作状态甚至无法同时答对 3、9、5。允许任意时长及折返。[主定理](research/tm17-probe/src/ProbeMin.lean)与[独立核算](research/tm17-probe/logs/audit.log)覆盖了 5 个自由位置的 115,856,201 种填法。 |
| [全零带数对枚举](research/tm17-counters/README.md) | 三张 3 态表分别枚举正整数对、非负整数对和正奇数对。采用 Relay 段长的 [CounterWide](research/tm17-counters/src/CounterWide.lean) 在 13 步进入 (1,1)，行内移动只需 4 步，换行需 q+15 步。另有 17 态版本。这些表自身不判素。 |
| [Latch17 的误停与回退](research/tm17-latch/README.md) | 将 Pivot17 的 O0 留空，从第 6 行起首次于 98=89+9 误停，漏掉 79+19。对任意 B≥6，[存在任意大的有解行](research/tm17-latch/src/LatchSix.lean)，让所有 6≤s≤B 的入口 (m−s,s) 都在可用分解之前误停。首次 O0 后 224 步内能精确回到 (88,10) 的填法只有两种，二者都能一般回退。 |

四个目录共 72 条 Lean 4.36.0 内核重放记录，去重后 59 个模块。附严格编译日志、独立模拟及来源。

---

> **范围声明 / Scope Disclaimer**
> 本仓库为 [CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 研究题 `L-goldbach-tm-goldbach18-behavior-challenge`（[Discussion #9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250)）的**阶段性公开研究笔记、Lean 4.36.0 形式化组件与精确障碍图谱**。
> - **研究进度**　尚未找到同时满足 `pairRules + boundary + halt + boot` 全部条件的 18 态图灵机；本仓库**不申请**平台验收或积分。
> - 所有排除结论均有明确的范围。历史各轮所述的任务状态和筛后计数以当时为准。

---

## R89 · 换行时的必要跳幅与三标记单行搜索

**[17 态](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)和 [16 态](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)全零带题仍未解出。** 本轮证明了一类换行方式的限制，另有两种同和回退方案、一张可精确计数的单行表。

### 为什么换行不能总在原处附近

[Cut](research/tm17-cut/README.md) 研究连续偶数每行选择一对素数的过程。无论如何选择，两项都不能把向上变化限制在某个固定常数内。证明先用连续合数限制受约束的一项，再取更长的合数段让另一项也无法成为素数。即便每对先按大小排序，同样的结论也成立。这是条件定理，不预设所有偶数都有分解。

从 6 开始，若选定一项在相邻两行最多增加 c，下降不限，最早失效的偶数如下。每个失效行本身都有分解。[Lean 递推](research/tm17-cut/src/CutGreedy.lean) 证明只保留每行能到达的最大项就能涵盖所有选法，[断点证明](research/tm17-cut/src/CutBlocks.lean) 包含可达的完整前缀。

| c | 0–1 | 2–3 | 4–5 | 6–9 | 10–11 | 12–13 |
|---|---:|---:|---:|---:|---:|---:|
| 首个不能到达的偶数 | 12 | 98 | 308 | 556 | 962 | 1832 |

[局部规则](research/tm17-cut/src/CutRow.lean) 允许失败时下降 1、奇数处下降 2，成功时只需在下一行保留至少一种可能的分解。再加空带启动、穷尽真停及时间条件，就能推出官网目标。[换行下界](research/tm17-cut/src/CutLimits.lean) 证明从 6 开始采用该方法的机器，最晚在换到 1832 时至少要有一次候选上界增长 14。限制只适用于这套搜索规则。

### 三组具体表

* [Fork16 与 Fork17](research/tm17-diagonal/README.md) 失败时变为 (p+1,q−1)，成功时变为 (p+1,q+1)。对任意 p≥2、q≥1、总和为至少 6 的偶数且右侧余带全零的预置输入，至多升行 q 次，至多更新 3q−1 次就到 (u,1)。16 态表最终周期运行，17 态表恰在 u 为素数时停机。从 (3,3) 出发两个上界都取等，第 12 行漏掉 5+7，17 态表在 2824 步误停。
* [Jump17 与 Jump16](research/tm17-jump/README.md) 给出 15 种布线，对任意预写偶数行 n≥6，从 (n−3,3) 出发找到左数最大的分解，或在无解时循环。98 行可以越过 (89,9)、(83,15) 到达 79+19。前十张代表表的停机方向与目标相反。
* [Hatch17](research/tm17-hatch/README.md) 对任意 n≥4，三枚预写标记即可搜索整行，无解真停，有解保留首对并无限计数。五标记版本只把最右一枚移动两格再运行一次，两次停机时间之差恰为有序素数表示数的 50 倍。n=24 的两次用时为 42145 和 42445 步，相差 300，对应 6 种有序表示。

四个目录附 Lean 4.36.0 源码、逐模块 `leanchecker` 日志、独立复算、来源与校验清单。共 73 条模块重放记录，去重后 55 个模块。
---

## R88 · 17 态机从空带连续升行 46 次，首个右合数出现在 98

**[17 态](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)与 [16 态](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)空带搜索均未解出。** 这轮的 17 态候选从全零带出发，已经能处理任意左合数和双素数。第一处失败是 (89,9)。98 有分解 79+19，这张表却没有继续检查到它。

### 从空带启动到右合数

[Turn17](research/tm17-turn/README.md) 用同一张表在 54 步后到达 (3,3)。左数为合数时，机器走到试除标记的末端再左移分隔位，恢复 (p−1,q+1)。双素数时，它把两段合并，直接进入同一个回退过程，到达 (p+q−1,3)。两条更新对任意符合条件的输入成立。

* 从空带经 46 次升行、68 次左回退，第 11,101,838 步到 (89,9)。第 11,509,430 步起永久向右移动。[精确轨迹](research/tm17-turn/src/TurnDrift.lean) 证明这张表的空带运行永不重复，全部 34 格都有指令。
* [右合数定理](research/tm17-turn/src/TurnKeep.lean) 证明，左数 p 是素数、右数 q 是奇合数、右端外全零时，从开始试除 q 的那一步起，基础表在任意时刻都无法再到达任何标准候选对。左边至少保留 p+1 个连续的 1，而标准候选左边只有两个 1。
* [检测表](research/tm17-turn/src/TurnSensor.lean) 可以识别所有右合数。E0 未定义时，从预置 (5,3) 在第 11,728,680 步真停。E0 改为 1RQ 时，可以从空带进入 (5,3)，却会从 (89,9) 误跳到 (99,4)。[全部 69 种填法和 17 个起态](research/tm17-turn/src/TurnStop.lean) 的空带停机时间只能是 0 或 1，两者都违反官网时间界。仍需实现右合数回退和整行穷尽后真停。

### 三个独立方向

| 路线 | 已验证的结果 | 适用范围 |
|---|---|---|
| [Lamp16](research/tm17-lamp/README.md) | 三个表项可变，65³ 张表共 4,394,000 个起态组合，进入右数 3、左数至少 3 的试除起点最少 116 步，达到下界的表与起态唯一。另证明任意满足 16 态官网目标的表均可保持全部停机时间补到 17 态 | 下界只对指定表族成立。这张最快启动表第 597 步进入右数固定为 2 的无限增长轨道 |
| [Ribbon14 和 Ribbon16](research/tm17-ribbon/README.md) | 预写队列判定器从 15 态减至 14 态。另加两态，同一张表既能处理预写队列，又能从空带自主开始并无限次试除 | 空带依次试除 3、5、7、9、13、15、19 等单数，缺数对生成与穷尽检测 |
| [Next17 的六段观测](research/tm17-observations/README.md) | 只给出六段共 322 步的读、写和方向，允许控制态依赖任意历史。实现这些动作至少要 17 态，17 态只有四张表，按重命名计。四表均无空带启动和真停机 | 仅限制保留这些动作的改造。改变中间轨迹仍有空间 |

四个目录均附 Lean 4.36.0 源码、逐模块 `leanchecker` 记录、独立复算、来源及校验清单，共 101 条模块重放记录，去重后 84 个模块。有限模拟用于核对时间与带形，所有无界结论另有 Lean 证明。

---

## R87 · 第 12 行的回退障碍与 15 态预写搜索

**[17 态空带搜索题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍未解出。** 这次找到 4 张能在预置 (3,3) 上连续升行的 17 态表，并用 Lean 证明了它们从第 12 行的合数出口出发，永远到不了标准下一对 (8,4)。该结论按真实双向无限带比较，允许任意长的折返。它只针对这 4 张表和指定构型。

### Phase17 的试除复用与回退

[新表](research/tm17-phase/README.md)固定 29 个表项，保留 E1 真停机。双素数通过后，机器自行把两个数合并，将原分隔位置用作下一轮试除计数器。从 (p,3) 开始，p 为奇素数时，四张表都能正确进入 (p+2,3)。所以从 (3,3) 可连续到达 (5,3)、(7,3)、(9,3)。

左数 9 的最大真约数是 3，试除出口的标记长度从 1 变成 2。[回退公式](research/tm17-phase/src/PhaseUnit.lean)说明旧分隔零留在原处，破坏了下一对的编码。[完整轨迹](research/tm17-phase/src/PhaseFour.lean)证明两组表分别在第 3,350 或 3,372 步进入右数固定为 2 的增长轨道，永不停机，完整构型也永不重复。[无限带不可达证明](research/tm17-phase/src/PhaseNever.lean)覆盖增长前后每一步。四张表从任意全零起态均会漂移，不能进入标准搜索。

[两套独立枚举程序](research/tm17-phase/dfs/README.md)另行检查五个自由表项共 69⁵ 种填法。若要求精确恢复有限纸带列表，前三次升行和第一次左合数回退各自筛完后剩 20、4、4、0 张表。**枚举覆盖性尚无 Lean 证明**，列表长度限制也不能套用于任意无限带运行。

[PhaseGoal](research/tm17-phase/src/PhaseGoal.lean) 对齐官网完整目标。充分条件仍要求同一张表实现空带启动、左合数回退和右合数回退。改变回退方式或调整固定指令仍有研究空间。

### 两项独立成果

| 方向 | 已证结论 | 限制 |
|---|---|---|
| [Packet15](research/tm17-packet15/README.md) | 15 态二符号机在任意合法有限队列上真停于第一项无分解的数。在依次预写所有偶数的单张无限带上，停机当且仅当存在偶数反例，停机时最小反例 n<t。测试 [4,6,11,8] 在第 2,196 步因奇数 11 停机 | 展开写入每个候选对，每行占 (n−3)(n+23)−5 格。空带指定初态进入二步循环 |
| [Next17 的最短准备时间](research/tm17-pocket/README.md) | 先用任意有限状态准备机从空带写入，再切到 R85 原表，最少准备 5 步。若交接时全部标记限于半径 3，最少 9 步。恰有 1、2、3、4 个标记的最小半径依次为 26、7、4、3 | 仍需外部换表。原表穷尽时循环，尚缺真停 |

三个目录均附 Lean 4.36.0 源码、逐模块 `leanchecker` 记录、复算程序、来源和文件校验清单，共 61 条模块检查记录，去重后 50 个模块。

---

## R86 · 16 态队列机能在预写纸带上真正停机

[Queue16 的转移表与证明](research/tm17-queue16/README.md)使用 16 个工作态、两个符号和一个未定义动作。输入可以是任意有限序列，每项 n≥4，占 n+5 格，只写五个 1。一次启动后，机器逐项搜索两素数分解，保留已经找到的分解，在第一项无法分解的数上停机。若所有项都能分解，就一直向右运行。这些结论覆盖任意有限长度、重复项、奇数和偶数。

把 4、6、8、… 编成一张固定无限纸带，只需按行号确定非零位置，无需预先知道素数。[QueueSpec](research/tm17-queue16/src/QueueSpec.lean) 证明，**在这张预写纸带上，机器停机当且仅当存在强哥德巴赫偶数反例**。若最小反例是 n=4+2k，执行 t 步后停机，则 t≥k²+5k+5 且 n<t。初态已重标为 0，也给出了补齐到 17 行的版本。

**[官网 17 态空带题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍未解出。** 这张无限带有无穷多个 1。Queue16 从全零带的指定初态出发会不断向右写 1。还需要在状态预算内实现启动和成功后的自主升行。R85 的 Next17 能用一个标记自行升行，但穷尽时进入循环。两张表的结论不能直接拼合。

[逐位生成输入的精确界](research/tm17-queue16/src/QueuePrefix.lean)也已验证。没有外部输入、无工作带、每步输出一位的 17 态控制器，最长能匹配前 25 格。按编号从 0 开始，写完第 0 至第 k 块（k≥2）所需的最少状态数恰为 k²+8k+4。这个限制不适用于能折返读写的图灵机。

[停机样例](research/tm17-queue16/src/QueueExample.lean) 以 4、6、11、8 为输入，Lean 证明唯一停机时刻是第 2,072 步。此处 11 是刻意选择的奇数，用来测试穷尽分支。独立 C++ 模拟对 4 至 98 的连续偶数共执行 15,247,468 步，有限记录只用于交叉验证。

| Next17 的三项独立结果 | 适用范围与结论 |
|---|---|
| [按前一指令改表](research/tm17-history/README.md) | 允许任意启动时长，随后逐步保留单标记轨迹的正常相对纸带，目标控制态由原机刚执行的指令决定。至少需 17 态。统一状态名后恰有四张 17 态表，均无停机格，也都不能从空带接上这段轨迹 |
| [单标记距离](research/tm17-distance/README.md) | 固定原表，任选起态，进入标准偶数候选所需的最小标记距离恰为 26。D 态从 −26 单标记启动，20,623 步到达 (23,3) |
| [缩短试除](research/tm17-range/README.md) | 从已经准备好的平方根试除入口出发，对所有 n≥3 都严格节省步数，包含合数回卷，最终后继配置相同。控制器仍需自行构造入口，小数边界已有独立证明 |

四个目录共 72 个模块检查记录，去重后 47 个模块。均含 Lean 4.36.0 源码、内核重放记录、独立模拟与校验清单。


---

## R85 · 17 态单标记搜索与穷尽的精确读数

[Next17](research/tm17-next/README.md) 只需启动一次。初态 0，读头在坐标 0，整条双向带只有 −27 处写 1。第 20,622 步进入 (23,3)，此后逐个搜索 26、28、30 等偶数。左项或右项为合数时都按 (p−1,q+1) 回退。双素数后的五步重用两段计数，借助 2 整除当前偶数的事实启动下一行。4 至 24 的偶数有独立的 Lean 分解证书。

**强哥德巴赫猜想成立，当且仅当这条轨迹从不重复完整配置。** 如果配置重复，循环最小周期为 2，纸带上连续的 1 的个数给出最小反例。见 [fixedStart、exactStart](research/tm17-next/src/NextSpec.lean)。

**只观察相邻两步也能识别反例。** [NextLatch](research/tm17-next/src/NextLatch.lean) 证明，时刻 t 读到 E1、紧接着读到 M0，恰好标志首次进入循环。存在偶数反例当且仅当这段读数出现一次，最小反例 n≤t+1。独立模拟从单标记运行 88,846,822 步到达第 154 行，有限记录只作复核。

[官网空带停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍未解出。Next17 依赖一个预写标记，且 34 个动作全有定义，穷尽时循环。相邻读数由外部观察者识别。尚未证明这条轨迹永不重复。

| 限制或独立路线 | Lean 已证结果 |
| --- | --- |
| [保留原运行的改表](research/tm17-next/src/NextRigid.lean) | 单标记轨迹在穷尽循环之外实际使用了全部 34 项指令。若至多 17 态的机器逐步保留正常搜索时的相对纸带和固定的状态映射，它与原机只差重命名，没有真停指令 |
| [空带起态与改表](research/tm17-next/src/NextRead.lean) | 允许任改空带不可达的 16 项，另 18 项仅保留或删除。任意起态从空带真停必在 3 步内，题目要求的 n≤10 已有逐项分拆 |
| [Overlap17 的最小周期](research/tm17-overlap-cycles/README.md) | R84 的另一张两标记表若首次在 n 行遇阻，最小周期 d 满足 6d=n³+6n²+20n+60。除无分拆外，所有分拆均由两项至少为 11 的孪生素数对较小项组成也会导致这张表遇阻 |

两个目录共 44 次 Lean 4.36.0 模块内核重放，去重后 38 个模块。均含源码、复核脚本、模拟记录和校验清单。

---

## R84 · 17 态双标记搜索与完整配置重复

**[官网 17 态空带停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)尚未解出。** 本轮用 Lean 证明了一条新等价式。对 [Orbit17](research/tm17-orbit/README.md) 这张具体的 17 态二符号表，强哥德巴赫猜想成立，当且仅当下面两条轨迹各自从不重复完整配置。两次都从状态 0、坐标 0 出发，只在指定两格预写 1，余下全为 0。

| 初始 1 的位置 | 进入首个指定行 | 搜索顺序 |
| --- | ---: | --- |
| −5、−3 | 101 步 | 8、12、16、… |
| −7、−4 | 221 步 | 10、14、18、… |

两列从 8 起覆盖全部偶数，4 和 6 有直接分拆。与 R83 的 Pulse17 相比，后续换行所需的非零标记已由机器自行生成。左右合数都能在原行正确回退。若某列有反例，程序在本列首个反例 n 处进入两步循环，纸带上恰有连续的 n+4 个 1。若在时刻 a<u 看到同一配置，则 n+5≤a。详见 [等价性证明](research/tm17-orbit/src/OrbitResult.lean) 和 [精确周期及输出](research/tm17-orbit/src/OrbitCycle.lean)。

**两个差距仍然存在。** Orbit17 需要两次带标记的启动，官网要求一次全零带启动。Orbit17 用完整配置重复表示反例，官网要求真正停机。它的 34 项动作全部有定义，空带第 12 和 14 步的配置相同。尚未证明两条指定轨迹都不重复。

| 其他成果 | 已证结果 | 限制 |
| --- | --- | --- |
| [Overlap17](research/tm17-overlap/README.md) | 从两个 1 启动，每次加二。第 98 行处理两次右合数后找到 79+19，继续到 106。若有分拆但无行搜索证书，则 n≡4 (mod 6)，且所有分拆的两项都是孪生素数对的较小项 | 右合数回退会跳过一个奇数候选。未证明每个有分拆的偶数都有证书，也无停机指令 |
| [Trio17](research/tm17-trio/README.md) | 任意给定偶数 n≥4，仅在 n−1、n+1、n+2 写 1。状态 0 启动，停机当且仅当 n 没有两素数分拆，停机时刻 t≥n。若 n−1 是合数，初始只需一个 1 | 仅处理输入所指定的一行，尚未自主换行 |
| [试除器与状态下界](research/tm17-divide/README.md) | 9 态双标记整除测试可真正停机。10 态单标记判素有三种轨迹输出。正反两个完整的 ColorCore 试除模板同时保留时，至少要 20 态，留出停机格则至少 21 态 | 下界只约束保留指定转移等式的实现，仍可同向复用或改变编码 |

四个目录均含 Lean 4.36.0 源码、严格编译脚本、内核重放记录、独立模拟和 SHA-256 校验清单。模拟仅用于核对有限样例。

---

## R83 · 17 态全零带连续加二与右合数回退

**[官网 17 态任务](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)尚未解出。** Ladder17 从全零带状态 0 启动，在第 80 步进入 (2,2)。它从 4 开始逐个处理偶数，完成 47 次加二，在第 17,225,168 步进入第 98 行。R82 的空带表每次加四，跳过了一半偶数。

第 98 行暴露出关键障碍。Ladder17 试到 (89,9) 后回到第 8 行，漏掉了 79+19。此后每隔 19,109,017 步又到第 8 行，左边多出 91 格，其中 90 格为 1。Lean 证明了整条空带轨迹永不停机且完整配置从不重复。由于这张表会丢掉没查完的行，这个结论不能推出强哥德巴赫猜想。

| 成果与源码 | 已验证的结果 | 适用范围 |
| --- | --- | --- |
| [Ladder17](research/tm17-ladder/README.md) | 双素数时从 (p,q) 自行转到 (p+q,2)。给出所有偶数行的转移和整条空带轨迹 | 逐时保留前 0 至 165 步完整配置就会保留全部空带行为。165 是最小界，修复需改变早期轨迹 |
| [Wide17](research/tm17-wide/README.md) | p≥5 为素数、q 为任意合数时，从指定入口恢复 (p−2,q+2) 并重建完整试除上界，解除 R82 仅在 q=9 时能正确重建右数的限制 | 从 (89,9) 可退至 (87,11)，但左合数时错误加一。空带不能启动所需搜索 |
| [Pulse17](research/tm17-pulse/README.md) | 一条固定可计算带上已证停机等价性和 m≤2t+4。触发条件 n+1 为素数时可将预写区段从 `1100` 改为 `0100` | 仍需外部提供 7 个起始标记和无限多、密度为零的右侧标记。全零带两步恢复初态 |
| [Tower17](research/tm17-tower/README.md) | 一张从全零带状态 0 真正停机的计时表。令 Y 为 4095 个 2 组成的右结合幂塔，步数 T 满足 2T+4≥Y²+3Y+94,353,746 | 只给出 17 态停机时间下界。没有按此范围验证偶数，也未排除更大的最小反例 |

四张表使用不同的控制指令或输入，尚未把空带启动、逐行搜索、右合数回退和穷尽停机接到同一张表上。四个目录各含 Lean 4.36.0 源码、严格检查脚本、内核重放日志、独立模拟和 SHA-256 校验清单。有限模拟仅供交叉核对。

---

## R82 · 17 态全零带启动与回退

**[官网 17 态任务](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)尚未解出。** 本轮已经用 Lean 证明一张具体的 17 态表能从全零带状态 0 启动，并自行完成 23 次换行。它从 6 开始，每次加 4，跳过了 8、12 等偶数。在第 98 行，它检查到 89+9 后丢失当前行，漏掉了 79+19。第 9,016,449 步起永久右移。

| 成果与源码 | 已验证的结果 | 使用范围 |
| --- | --- | --- |
| [Ascent17](research/tm17-ascent/README.md) | 第 46 步进入 (3,3)，第 4,350,616 步到达 (95,3)。对任意素数对 (p,q)，可自行转到 (p+q+1,3) | 这张表没有停机指令。若另一张 17 态表逐步保留它从时刻 0 到 2958 的全部配置，两张表必然相同。2958 是最短的此类界 |
| [FullNine17](research/tm17-fullnine/README.md) | 从指定入口出发，若 p≥5 为素数、q 为奇合数，可从 p−2 的最大试除上限 p−3 重新检查。q=9 时右侧也正确变为 11。新表能检出旧表漏掉的 209 的因子 19 | 对 q>9 仍需处理剩余标记。此表从全零带状态 14 启动在第 387 步后永久左移 |
| [试除定理与 Gap11](research/tm17-gap11/README.md) | 同一定理覆盖 64 种符号组合。两张 11 态表分别在输入为素数、合数时停机，证明给出精确步数 | 唯一的 1 位于坐标 n≥2。值 n 来自标记距离。全零带不会启动这个测试 |
| [空带停机时间与首个标记](research/tm17-blank-budget/README.md) | 设 B(17) 是 17 态全零带上有限停机时间的最大值。公开 Lean 目标等价于若存在最小反例 m，则 m≤2B(17)+4。另证首写 1 后的单标记判据 | 古典逻辑等价式。没有算出 B(17)，也没有证明这个不等式。单标记判据要求同一张表能先从全零带产生指定配置 |

[ColorAscent](research/tm17-gap11/src/ColorAscent.lean) 说明如何修改第一张表。保留 10 个试除状态，即可改写状态 0、2、3、4、9、14、15 的全部 14 项动作，标准试除入口到出口的结果和耗时仍然成立。改动后的启动、跨行和停机条件需要重新证明。FullNine17 使用另一套纸带编码，不能直接把它的回退定理套到 Ascent17 上。

四个目录都包含 Lean 4.36.0 源码、严格检查脚本、内核重放记录和 SHA-256 校验清单。具体步数与有限样例的独立模拟只作交叉核对。

---

## R81 · 17 态搜索的输入条件与启动证明

**[官网 17 态全零带题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)尚未解决。** 下列结果分别使用不同的初始纸带或转移表。命题中的停机指下一步没有定义，重复配置单列说明。

| 设计 | 能证明的结果 | 尚需提供的条件 |
| --- | --- | --- |
| [Square17](research/tm17-square/README.md) | 一张确定的表从状态 0 开始，依次检查所有偶数 4、6、8、…，在首个无分解偶数 n 处停机，并有 n≤t | 除 0、1、2、3 外，需在 k²−17、k²−14、k²−13 写 1，k≥5。每行三处标记，无需预判素数 |
| [Beacon17 选择起点](research/tm17-switch/README.md) | 两次运行的输入仅第 0 格不同。也可固定同一条输入，改用两个起态。至少一次停机当且仅当有偶数反例 | 右侧预置四格周期。固定纸带上单台机器的存在性证明按是否有反例分情况，未给出事先选定这台机器的方法 |
| [Beacon17 单条带](research/tm17-plan/README.md) | 一次运行即可保证存在反例时停机。对每个反例 m，排程会选中它或另一个反例 m+2。排定的偶数占比趋于 1 | 预先拼接 `11` 和 `0011`，需要对部分偶数做有限的素数对检查 |
| [Cascade17 两标记启动](research/tm17-sparseboot/README.md) | 从 −13、0 处的两个 1 启动，第 892 步到达 (7,3)，可自主推进到第 98 行。任意起态和至多一个 1 均无法进入标准候选 | 限于这张表。它没有停机指令，在 (89,9) 后持续右移，漏掉 79+19 |

[Square16](research/tm17-square/src/DenseOrbit.lean) 进一步给出同一张平方位置纸带上的 16 态版本。完整配置重复当且仅当有反例，首个失败产生二步循环。[四格周期分类](research/tm17-switch/src/BeaconBareResult.lean) 覆盖原始 Beacon17 在全带重复 `0011` 时的所有 68 种起态和相位组合。66 种至迟在第 2,238 步停机，均无法满足反例时间界。另两种在两个配置之间反复运行。

每个目录包含 Lean 4.36.0 源码、严格检查脚本、内核重放记录和独立模拟。文中次数与时刻的有限复核只用于检查具体实例。

---

## R80 · 17 态机在两张周期纸带上实现搜索和真实停机

**[Beacon17 的主结果与复核方法](research/tm17-beacon/README.md)**　同一张 17 态二符号表从状态 0 分别运行两次。第一张纸带检查 6、10、14、…，第二张检查 8、12、16、…，4 单独由 2+2 处理。每条带的右端重复 `0011`。至少一次运行停机，当且仅当存在强哥德巴赫偶数反例。任一次在第 t 步停机都能给出反例 n≤t。Lean 证明见 [suppliedTarget](research/tm17-beacon/src/BeaconTarget.lean) 和 [timedFirst0](research/tm17-beacon/src/BeaconZero.lean)。

**[官网空带题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍未解决。** 官网要求一次运行，从全零纸带开始。当前表在空带上从所有 17 个起点都不停机。要解决原题还需让机器自主生成下一行所需的标记，并在同一次运行中覆盖两类偶数。

* [有限纸带](research/tm17-beacon/src/BeaconFinite.lean)　附加 k 组 `0011` 可检查步长 4 的 k+1 行。[条件步长 2](research/tm17-beacon/src/BeaconTwo.lean) 只需附加 2k 个 1，要求相邻待查偶数之间的奇数均为合数。满足条件的区间可任意长。另有从 1328 连过 16 行到 1360 入口的具体 Lean 证书。
* [Period17](research/tm17-period/README.md)　先用外部观察识别穷尽。Beacon17 改用两次不同的左扫，将穷尽转成唯一未定义的 C1 指令。
* [Gather17](research/tm17-gather/README.md)　给定一行时，左右合数都能正确下降。另给出只改一条指令的两种版本，分别用停机和配置不重现识别存在分解。
* [Cascade17](research/tm17-cascade/README.md)　无需预置后续行即可成功复位并处理左合数。从 (3,3) 连过 46 行，在第 98 行的 (89,9) 走入错误分支。98 仍有分解 79+19。
* [Bridge17 的限制](research/tm17-reverselock/README.md)　存在任意大的合法首个分解，使 R79 的 reverse 表在紧接的偶数试除后进入封闭区域。结论对四个空槽的任意填法成立。

本轮五个目录均提供源码、许可、复验脚本和 Lean 4.36.0 内核重放记录。有限测试和全称证明分别列出。
---

## R79 · 17 态机的十步换行、回撤距离与有限输入判定

[官方空带停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍未解决。本轮实现了无需预置下一行长度的换行。左合数下降和右合数回撤还需要在同一张表上接通，搜索穷尽时也必须真正停机。以下目录附有 Lean 4.36.0 源码、内核重放记录和独立检查程序。

* **[Bridge17 的十步换行](research/tm17-bridge/README.md)**　两族表都能原地利用左右两段长度从双素数出口生成下一行试除入口。右项 q≥3 且总和为偶数时，上限 q−1 足够检出非平凡因子。一张表从全零带 P 第 45 步到达 (3,3) 的成功配置，第 55 步进入 (6,2)，第 104 步检出因子 2。此后每 50 步向右移 6 格，无法到达 (5,3)。
* **[回撤至少需要 2p+8 步的条件](research/tm17-bridge/DISTANCE.md)**　对这两族表，若要求从任意给定奇素数对 (p,3) 开始都不误收下一对 (p+2,3)，从 p+3 的合数出口到下一对规定试除入口就有这一距离下界。该条件强于官网的空带要求。证明用到了[适用于任意状态数的纸带引理](research/tm17-bridge/src/FarMarker.lean)。另附 4096 步有限搜索记录。
* **[Fork17 的右合数分流](research/tm17-fork/README.md)**　给出旧控制把右项 3 和 9 带入完全相同配置的条件。改动后，奇素数到 J0，奇合数到 J1，素数 p≥3 与奇合数 q 能回到 (p−1,q+1)。p≥7 时，下一步的偶合数分支会重复原入口。
* **[固定 Relay17 的所有有限输入](research/tm17-boundary/README.md)**　任意初态和有限个 1 的纸带上，停机均可判定。取包含初始头位与所有 1 的区间，直径为 N。若 t 步停机，必有 t < 17·(N+2)·2^(N+1)。[判定程序](research/tm17-boundary/finite.py)可检查具体输入。R78 中的无限平方标记纸带超出本定理的范围。

---

## R78 · 17 态机的跨行搜索与右合数回撤

[官方空带停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍未解决。以下是四张不同的表。Relay17 已经在给定纸带上证明两项停机要求。Lift17 能从全零带自行产生后续行，但右合数使它过早离开当前行。各目录均含源码、Lean 4.36.0 内核重放记录和独立测试。

* **[Relay17 的两项停机定理](research/tm17-relay/TARGET.md)**　[对照题面](research/tm17-relay/src/RelayTarget.lean)只改初始纸带。用一张固定可计算的无限带，从状态 0 停机当且仅当存在偶数反例。若 t 步后停机，最小反例 4+2k 满足 k≤t 且 k²+14k≤t+10。[输入的右尾](research/tm17-relay/README.md)由五个平方数条件确定，预先给出行长。换回真正空带，这张表一直向右移动。
* **[Lift17 的全零带轨道](research/tm17-lift/README.md)**　510 步到 (7,3)，此后访问所有不小于 10 的偶数行，永不停机且不重复相对配置。首次提前离开在 (89,9)。[任意长的连续漏检段](research/tm17-lift/src/LiftDesert.lean)证明，任给长度和起点下界，都能在空带轨道中找到这么多连续的偶数行，每一行都在右合数处提前换行。
* **[Cap17 的右合数回撤](research/tm17-return/README.md)**　从给定的左奇素数 p≥7、右奇合数 q 的试除入口回到 (p−2,q+2)，新左项的试除上限为 3。若两项都为素数则能正确换行。[固定上限障碍](research/tm17-return/src/CapLimit.lean)给出任意大偶数行，在 (p,9) 首次遇到右合数，下一对左合数能避开任意预定的有限试除范围。
* **[Refill17 的左项补回](research/tm17-refill/README.md)**　两种控制能把任意双奇素数 (p,q) 接到 (p+q+1,3)，总和增加 4。另一种从全零带 5571 步到 (26,2)，此后到达无界大行。第 148 行在 (139,9) 之后跳到 166，漏掉了 137+11 等分解。

---

## R77 · 17 态机的换行障碍和空带分类

[官方空带停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍未解决。本轮按起点区分预置行、成功信号和全零纸带。每个目录都附有 Lean 源码、内核重放记录、独立复核程序和校验清单。

* **[Dual17 两格穷举](research/tm17-dual-reset/README.md)**　从第 12 行的 (7,5) 成功信号出发，固定其余 32 格，任填 J0、Q0。[全部 4,761 种](research/tm17-dual-reset/src/DualStats.lean)中 1,675 种停机，3,086 种一直运行，最晚停在第 170,522 步。[任意跳行障碍](research/tm17-dual-reset/src/DualBarrier.lean)排除了第 14 行及之后每个偶数行的合法入口，包括假设中没有分解的行。[离线查询表](research/tm17-dual-reset/Dual17.html)可逐项查看。
* **[Stride17 奇数步进](research/tm17-stride/INPUT.md)**　固定一张表，从指定的 (n−3,3) 出发，对所有偶数 n ≥ 6，停机当且仅当 n 没有两素数分解，且停机时满足 n ≤ 2t+4。[空带分类](research/tm17-stride/README.md)证明，任填 J0 和初态都到不了该奇数对入口。60 种组合停得过早，1,113 种一直运行。
* **[六标记表的读出条件](research/tm17-shuttle/README.md)**　对任意预置行 n ≥ 4，观察状态和两格即可判定。只看状态和当前格时，一位外部记忆足够。无记忆规则的下界用到奇数行。这台机器没有停机指令。
* **[Recover17 七种跨行控制](research/tm17-cross/README.md)**　七种填法都能使总和增加 4，左项同时减少 2。给出了下一行成功的充要条件，也证明这些机器从标准预置偶数行出发最终都会停机。

---

## [17 态 Recover17 的 1,173 种空带组合全部判定](research/tm17-clock/README.md)

* [Lean 总定理](research/tm17-clock/src/WheelResult.lean)固定其余 33 格，穷尽 Q0 和初态。53 种组合停机，1,120 种永不停机。最晚停机为 1,509 步，只有原始 K 起态与 Q0 = 0RG 达到。所有停机都早于官网条件允许的时间。
* [有限带段重放](research/tm17-clock/src/Ray75.lean)允许纸带在读头身后增长。对最后 30 种，[逐轮增长证明](research/tm17-clock/src/WheelStarts.lean)给出一列 Q0 返回点，其中一段连续的 1 增长 2 至 5 格，完整配置从不重复。
* [最小反例的分情况判据](research/tm17-clock/src/FoldClock.lean)允许不同余数使用不同机器。[每次加 6 的方案](research/tm17-clock/src/Stride17.lean)仍需要合规的启动与换行，以及余 4 的处理。上述分类只涉及特定家族，尚未解决官网 17 态停机题。

---

## [17 态空带机 Fold17 的二步循环和动作记录](research/tm17-fold/README.md)

* [全时刻定理](research/tm17-fold/src/FoldResult.lean)证明，从初态 0 的空带出发，完整配置出现重复当且仅当强哥德巴赫反例存在。[重复分类](research/tm17-fold/src/FoldCycle.lean)证明唯一可能的循环在 B 和 M 之间往返，周期恰好为 2，纸带给出最小反例。构造改编自 skayla2007 与 OpenAI Codex 的已验收程序。
* [动作记录的唯一性](research/tm17-fold/src/Rigid17.lean)仅用前 1,541 步的写入和方向确定整张 17 态表，允许状态改名。任何保留这段动作且留有停机格的表至少需要 18 态。只删指令时[最晚在 1,024 步停机](research/tm17-fold/src/Prune17.lean)。两项限制均针对指定表或记录。
* [第 98 行](research/tm17-fold/src/FoldFront.lean)已从空带通过 (89,9)、(83,15) 到达 (79,19)，然后进入第 100 行。这张表始终不停机。[现行题目](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)要求遇到未定义指令停机。此处没有解决停机问题，也没有证明强哥德巴赫猜想。

### 三条并行路线

* [Dual17](research/tm17-dual/README.md) 完成单行扫描时可独立留出 J0 与 Q0 两个转移格。全部 4,761 种填法共享该结论，空带启动和持续换行仍待统一。
* [Recover17](research/tm17-recover/README.md) 在预置的偶数行上必停机。模 6 余 0 或 2 时能准确判定是否有素数分解，余 4 时得到额外条件。
* [SparseRight](research/tm17-sparse-right/README.md) 两张表只差 J0 的一个方向位，各自验证了不同的回撤分支。两张表都无法从空带进入搜索。

---

## [17 态机 Gap-J　局部观察有周期，完整配置从不重复](research/tm17-gap-j/README.md)

* 这张表从初态 0 的空带自启动。每走完一轮 193,526 步，就回到局部数对 (5,2)，左侧多出 56 个 1。[Lean 总定理](research/tm17-gap-j/src/GapJResult.lean) 证明所有时刻都有配置，任意两个不同时刻的完整配置都不相同。
* [半带观察定理](research/tm17-gap-j/src/GapJWindow.lean) 证明一个更细的现象。对任意固定 r，足够晚后，状态和相对位置 i ≥ −r 的所有符号每隔 193,526 步完全相同。有限窗口重复不足以判定整带循环。
* [最小周期证明](research/tm17-gap-j/src/GapJPeriod.lean) 确定，单看状态就已经有最小最终周期 193,526。对于任意 t ≥ 645,796,350，运行这么多步后，整条纸带上的 1 都[恰好多出 56 个](research/tm17-gap-j/src/GapJWeight.lean)。
* 对这张具体表，满足新题仍等价于强哥德巴赫猜想。该例说明局部观察的局限，尚未解决 17 态空带搜索。

---


## [17 态空带搜索　六张表的限时反证](research/tm17-long/README.md)

按[新题 #15484](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484)验证。研究仍在继续，尚未构造出合规机器。

* [Long17 的完整空带轨迹](research/tm17-long/src/LongInputs.lean) 最后一个标准入口是第 13,116,124 步的 (89,9)，未到达 98 的首个分解 79+19。它在第 18,641,697 步停机。[Lean 反证](research/tm17-long/src/LongRefuted.lean) 还证明了步数界内不存在反例，因而这张表不满足正式要求。
* [通用下界](research/tm17-long/src/LongCutoff.lean) 证明任何合规机器至少能执行 18,666,048 步。[六个代表及其状态改名](research/tm17-long/src/FamilyIndex.lean) 均已由 Lean 排除。邻域枚举和改名类计数见[独立计算](research/tm17-long/controls/README.md)。
* [新的充分条件](research/tm17-long/src/Right17.lean) 允许不同纸带表示同一数对，只在有机会到达的搜索入口上要求正确行为。另有 [Gap17](research/tm17-long/variants/Gap.md) 的两段右数试除和 [Sparse17](research/tm17-long/variants/Sparse.md) 的五标记编码。

---


## [17 态空带搜索新规](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)与两种控制方案

2026 年 12 月 28 日复核时，旧 17 态严格行为题已存档。新题只考察状态 0 的空带运行。除停机等价外，若走 t 步停机，还须给出不超过 2t+4 的偶数反例。以下为阶段性结果，均未解决新题。

* [按新题写出的 Lean 归约](research/tm17-split/src/Target17.lean) 用 `Iff.rfl` 核对公开目标。[步数界](research/tm17-split/src/Bound17.lean) 对允许跳过已排除候选的逐行搜索成立。仍需在同一张表上满足全部前提。
* [Split17](research/tm17-split/README.md) 对任意数对完成单行搜索。固定其余 33 格时，无论如何填写 O0，均无法从 (7,5) 出口到达 (11,3) 出口。证明覆盖任意等待时间和任意多次重访。
* [ResetD](research/tm17-reset/README.md) 能在 87 步启动并正确合并所有双素数对，但空带轨迹会无限增长，永远到不了应当检查的 (3,3)。从 B 或 D 出发，C0、C1、Q1 在任意纸带上都不可达，改动这三格的 328,509 种方案都无效。

---


## 17 态严格行为题的两项进展

* [一张使用局部回写的新表](research/tm17-local/README.md)在左项未过筛时仅读到右段的首格，移位只用 2p+6 步。空带 23 步启动，单位输入两步精确停机，全部双素数正确合并。完整方窗仍止于 24。
* [固定右数 31,397 的 27 个输入](research/tm17-column/README.md)可强制合规机器在整列上准确判定左数的素性。只用一元有限状态判定器读取奇数左项，判至 53 恰需 17 态，判至 55 恰需 22 态。即使允许根据右数另选判定器，也不存在统一的有限状态预算。

---

## [17 态专题　两张模 6 表在空带上几乎每轮都误合并](research/tm17-density/README.md)

* [Lean 总定理](research/tm17-density/src/Result70.lean)证明正确轮次无穷多，且在任意足够长的连续区间里，正确比例都趋于零。另给出任意长连续误合并的显式起点。
* [一般判据](research/tm17-density/src/Periodic70.lean)适用于从右数 2 开始递增、接受条件满足左项固定步长重复性的扫描策略。没有排除其他 17 态方案。

---

## [17 态行为挑战　升序试除、模 6 控制器与空带反例](research/tm17/README.md)

* [#14508](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/14508) 的两个 Core12_Upward 和 Core13_Halt 在任意 n≥2 上有精确出口。合数出口的空格位置由最小素因数确定。
* 另给出三张 17 态表，均满足空带启动、单位精确停机、全部双素数合并。两张模 6 表在 2 至 24 内的全部 529 个数对上都正确，空带永不重复，却会对每个 p=30m+25 错误合并 C(p,3)。[精确时刻与无限族证明](research/tm17/src/Schedule68.lean)。
* 这是独立于 18 态任务的阶段性研究。17 态完整条件仍未达成。

---

## [R68　保持局部回写或逐条指令时的压缩下界](research/r68/README.md)

* [R44 的 31 项接线与三格回写](research/r68/control.md)一旦保留，单要求 `C(1,6)` 最终在任意纸带上停止也至少要 18 态。达到这项弱条件的表满足全部数对更新，但单位停机带在 −2 处多了一个 1。
* [逐条指令都相容的状态合并](research/r68/new/FoldLimit68.lean)无法将 R57 压到 17 态。R56 奇偶筛却恰可压到 [14 态](research/r68/Fold68.md)，已证明所有输入的失败条件。

## [R67　以有限图证明无限运行](research/r67/README.md)

* [119 份证书的检查与计数](research/r67/new/Result67.lean)从 R66 的剩余集合中再排除 4,572 张。固定入口 O 的三族筛后还有 14,093,699 张。对 one 的六个特例得到第二种证明，未重复计入。
* [检查器可靠性](research/r67/new/Sound67.lean)和[独立 Python 复核](research/r67/Audit67.py)均公开。图中允许存在非确定分支，检查每种可能读数都能继续运行。

## [R18–R55 图灵机源码索引和历史复验](research/history/README.md)

* 索引可按指定 R 起态机、#9250 行为构造或单个模块选取依赖。2,962 个 Lean 文件保留历史版本及上游归属。打包复核了全部文件摘要与依赖，并重建和重放了 `Base`、`UnitExit` 两个样例。

---

## [R66　整个 one 四槽改写族不满足精确停机规范](research/r66/README.md)

* [通用排除定理](research/r66/new/Terminal66.lean)覆盖 one 底表上 G0、K0、L0、M0 的 28,398,241 种取值。入口为 O，启动和停机状态任意。最后六项由[二进制进位、交替块扩展](research/r66/growth.md)及[两种间距的计数器](research/r66/counting.md)排除。
* [合计上界](research/r66/new/Result66.lean)从 17,404,203 降至 14,098,271，仅剩 fast 和 mid 两张底表。34 个新增 Lean 模块已通过内核重放。结论限于 R62 指定空间，#9250 仍开放。

---

## [R65　三张底表的四项都必须改](research/r65/README.md)

* [三改分支全部排除](research/r65/new/Result65.lean)。在 R62 限定的 4,174,541,427 张表中，G0、K0、L0、M0 只要保留任一原动作就会失败。尚有 17,404,203 张四改表未排除。见[连续增长和交替增长](research/r65/growth.md)与[离线回放](research/r65/Orbit65.html)。
* 从讨论区的 Split18 得到[一元筛选的精确状态数](research/r65/split.md)。仅靠一个固定状态转移函数逐个读入右数，判素至 24 恰需 8 态，至 25 恰需 20 态。该下界不涵盖所有可改写纸带的图灵机。49 个新增 Lean 模块均通过内核重放。#9250 仍开放。

---

## [R64　第一张底表必须四项全改](research/r64/README.md)

* [one 底表的三改分支全部排除](research/r64/new/FourRequired64.lean)。三张底表合计，改三项的筛后表从 973,875 张降至 93,367 张，改四项仍有 17,404,203 张。[R64 的精确差集](research/r64/new/Result64.lean)比上轮多排除 24,976,535 张。
* [两条输入轨迹何时能相遇](research/r64/rule.md)和[任意合法输入上的局部漂移排除](research/r64/wide.md)适用于满足规定数对规则的任意状态数机器。46 个 Lean 模块重放通过。#9250 和指定原机的无重复问题仍开放。

---

## [R63　六组动作配对联合筛](research/r63/README.md)

* 在 R62 的四项联调空间内，[六组配对共同留下 42,474,105 张表](research/r63/new/Combined63.lean)，至少排除 4,132,067,322 张。筛后恰好改动三项的分支剩 [973,875 张](research/r63/new/Narrow63.lean)。这些数字只描述指定底表和筛选条件。
* [5,708 份证据的独立复核](research/r63/logs/audit.txt)与 Lean 计数一致。新增 33 个模块全部通过内核重放。#9250 和指定原机的无重复问题仍开放。

---

## [R62　排除 R61 全部接线，四项联调至少要改三项](research/r62/README.md)

* [R61 的 1,566,579 张表已全部排除](research/r62/new/Eliminate62.lean)。沿用三张底表，L0、M0 均须改变，G0、K0 至少改变一个。[联合计数](research/r62/new/Coupled62.lean)在四项同步开放的 4,174,541,427 张表中，至少排除 3,967,083,815 张。这个范围包含 R61，不能重复计数。
* [离线回放最后 15 张表](research/r62/Returns62.html)展示局部返回与持续扩张。新增 57 个 Lean 模块均通过内核重放。当前连续正确窗口仍为 2 至 24，#9250 仍然开放。

---

## [R61　89 条错误合并路径与接线排除](research/r61/README.md)

* 在 R60 的三张底表上，分别放开 G0、K0 或 L0、M0。去重后共有 1,566,579 张表，Lean 严格排除其中 72,131 张。其余表的判定见 R62。
* [89 份证据](research/r61/new/Patterns61.lean)和[按表计数的证明](research/r61/new/SliceFinal61.lean)均通过内核重放。[手机离线回放](research/r61/Masks61.html)可下载后打开，默认展示 C(2,25) 在第 174 步错误合并的路径。

---

## [R60　18 态启动修复与 25 的接线限制](research/r60/README.md)

* [17 态底表](research/r60/boot.md)至少需要两个初始标记。[改一个旧动作再增一态](research/r60/ignite.md)即可在空带 31 步启动，单位输入 10 步停机。连续正确上限为 24，C(2,25) 仍出错。
* [86 张候选表的逐表排除与接线限制](research/r60/patch.md)提供可复用的相遇证书检查器。[普通更新的擦写下界](research/r60/drop.md)涵盖任意满足规则的 18 态表。[单侧重复判据](research/r60/seed.md)只用 13 个动作就能排除一族任意补全。
* [指定原机的四点判据](research/r60/flow.md)只观察同一格在 t、t+1、t+5、t+61 的位。能否普遍排除 0101 仍待证明。

---

## [R59　四个测试输入与单格观测](research/r59/README.md)

* [固定十一行的控制器](research/r59/drift.md)在全称推进条件下，循环净位移之和的最优上界为 7，这里只计不同且大于 1 的绝对值。按全表循环选例，最早的四项测试为 11、13、21、25。[任意接线的跨输入碰撞检查](research/r59/seed.md)也能筛掉部分候选表。
* [整段擦除和回填表](research/r59/boot.md)修正了两个 25 样例，又在 11 漏判，空带第 1904 步停于 H(16)。[指定原机单格观测器](research/r59/flow.md)从时刻 0 即可运行。[手机离线演示](research/r59/Cell59.html)可下载后打开。

---

## [R58　纸带擦写下界与单格预警](research/r58/README.md)

* [任意 18 态接线](research/r58/boot.md)若满足数对、单位输出和停机规则，每次合并必须擦写次块至少 ⌊q/18⌋ 个不同位置。[固定十一行](research/r58/direction.md)时可加强为 ⌊q/11⌋。另有[空带运行时间的渐近下界](research/r58/seed.md)。
* [自映射幂的精确判据](research/r58/powers.md)适用于任意标签。只查询同一 18 元映射的全部起点时，从 4 开始正确判断素性的右端最大为 214。[指定原机的单格预警](research/r58/flow.md)仍需排除首次超阈值。

---

## [R57　临时改写、双向检测与空带真错误](research/r57/README.md)

* [新 18 态表](research/r57/boot.md)通过全部 2 至 24 的数对更新及所有双素数合并。第 2,510 步遇到 C(25,3)，永远到不了规定的 C(24,4)。[手机逐步模拟](research/r57/空带轨迹.html)可下载后离线打开。
* [只读和改写的能力](research/r57/scans.md)给出多路独立扫描的精确上限，以及允许重写时的状态数和轮数关系。另有[任意合规机器的时间下界](research/r57/seed.md)和[指定原机在失败行内的必要条件](research/r57/local.md)。

---

## [R56 图灵机研究](research/r56/README.md) 与 [UnarySampleKit](tools/UnarySampleKit/README.md)

* [七行接线的三类空带轨迹](research/r56/三分法.md)。在固定十一行、其余七行走指定路线的 18 态表中，17,280 张通过首八例。它们按空带结局等分为三组，全部在 `C(2,11)` 出错。
* [任意合规机器的时间下界](research/r56/越界下界.md)来自两段越界记录。另有[指定 R 起态机的局部重复条件](research/r56/flow.md)。首次信号仍未排除。
* [独立 Lean 工具](tools/UnarySampleKit/README.md)给出任意状态预算下有限一元样本可实现的充要判据、显式构造与小证书界。仅依赖 Mathlib。

---

## [R41–R42 图灵机研究与复验](research/r42/README.md)

* [#9250 共用回写的状态下界](research/r42/shift/README.md)证明指定子类的最小状态数为 21，并给出 28 步启动的完整表。限制包括固定的回写动作、C 读零停机及两处指定的左移接线。一般的 18 态挑战仍开放。
* [指定 R 起态机的入环判据](research/r42/motion/README.md)只需观察四次状态。另证明局部检查的成本及一类 Presburger 不变量的局限。尚未排除空带运行中出现相应读数。
* [十五态固定核](research/r42/sparse/README.md)证明完整规格迫使 Y 读零实际执行。附本批 91 个新增 Lean 模块、核验记录和复验脚本。

## [R32 研究更新与复验](research/r32/README.md)

* [#9250 的合并出口表](research/r32/shift/README.md)在同一张 18 态表上实现空带 20 步启动、单位 2 步停机和全部非双素数移位。它也会错误移位所有双素数，空带第 39 步误停。附可达关系的全称证明及独立模拟器。
* [另一张 R 起态机的周期分类](research/r32/motion/README.md)证明任意整带的原地闭路最短周期只能是 2，并给出宽度为 $m$ 时的 $O(m^6)$ 运动时限。空带能否永远避开该周期仍开放。
* [联合筛](research/r32/sieve/README.md)排除首次筛空深度低于 1553 的情形，给出深层素数的分散度下界。强哥德巴赫猜想仍开放。

## 核心成果一览 / Highlights

### 1. 五份独立严格编译通过的 Lean 4.36.0 证明文件（`lean/`）
均仅 `import Mathlib`，在 `goldbach-proofs` 锁定的 **Lean 4.36.0** + Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) 环境下以 `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` 零警告通过，零 `sorry`、零 `native_decide`，53 条 `#print axioms` 全部严格落于标准公理 `[propext, Classical.choice, Quot.sound]`（详见 [`proof-audit.txt`](proof-audit.txt)）：

| 文件 | 核心已证定理 | SHA-256 |
| --- | --- | --- |
| [`lean/Div8Core16T.lean`](lean/Div8Core16T.lean) | **16 转移无损判素核 `DIV8_16T` 全称正确性定理**（在 `xiyveyveyve` 17 转移 `DIV8_#9` 上再省 1 格：`7(0)` 与 `8(0)` 均自由，18 态下留 **19 个自由非停机格**！全称证明对全部 `n ≥ 2` 与任意外侧纸带永不访问 `7(0)`、左侧 `00` 保护壁绝对安全、`8(0)` 处右探 1 步精确等价于 `Nat.Prime n`） | `773606DB1ACBD748D964976E8AAA1E16ACA97A523759B1628BF4F544B31B78FF` |
| [`lean/F12PairRules18.lean`](lean/F12PairRules18.lean) | **单一 18 态机全称 `100% pairRules` 定理**（`PASS #1` on 12-state clean core `f12_k1`：`pass_pairRules`、`pass_pairRules_official`、`pass_halt` 对全部 `p,q ≥ 2` 成立）+ `pass_boundary_obstruction` 精确障碍（`C(1,q)` 2q+30 步去 `pair(q+2,0)`） | `14A9AEB078D6B3857A25AE7C69A9A20AEED64268F40FC8160226A8E1F3343B5A` |
| [`lean/NonInner9Cores.lean`](lean/NonInner9Cores.lean) | **100% 非 `Inner9` 原创核心**：8 态单零安全蛙跳整除核 `LF8_DIV`（比 `Inner9` 少 1 态，`lf8_div_spec`/`lf8_div_guarded` 构造性仅用 `[propext, Quot.sound]`）+ 12 态零漂移双洞素性核 `K12_CYC` + 15 态 `K12_GB15 (f : Free9)`（内置 2 步 `B(1,q)` 与全称 `DP/LC/RC` 出口） | `CF2A86529F56AE18075C54AD3534736C573DC1B239A7E993315C0A7429802078` |
| [`lean/F13BoundaryAndIso.lean`](lean/F13BoundaryAndIso.lean) | PR `#10822` (`M_prim11_ZH`) 与 `Keep14Core` 左右镜像精确双模拟同构（`m_prim11_zh_step_bisim`/`run_bisim`）+ `Keep13` 边界死循环（`keep13_boundary_never_halts`）+ 唯一 3 格 8 步边界 `f13m1c1_b3e`（留 9 自由格 `Free9`） | `B1ACC19D410546023009438C1EA0FB0D7734EC292DA5DF02EFE2E0F87C7EBDE9` |
| [`lean/FastCoreSkeleton.lean`](lean/FastCoreSkeleton.lean) | 参数化 `FastCore (bi bj bk : Bool)` 覆盖全 8 种 `(i,j,k)` 极性（含 `FastCore0`/`CatalanMersenne16` 11 态核）与 `pairRules_of_flexible` 桥接框架 | `4D3A8DAEE998DFEDA9CBAE0B5BE5C373FBA4F7E498A2F4B6A8A75F0956BA8A5D` |

### 2. 九台独立复核通过的完整工作机（`machines/`）
- [`machines/G19J0_RECORD_S21.json`](machines/G19J0_RECORD_S21.json) & [`machines/M19J0_RECORD_S21.json`](machines/M19J0_RECORD_S21.json)：**21 态**完整通过 `B(1,q) + pairRules + halt`（基于去 `E` 13 态零漂移核 `G19_C13_J0FREE` / `M19_C13_J0FREE` + 7 态线性无移位环控制器）。
- [`machines/X4_LIN_K14_S21.json`](machines/X4_LIN_K14_S21.json) & [`machines/X4_LIN_FC15_S22.json`](machines/X4_LIN_FC15_S22.json)：**21 态 / 22 态 100% 全线性（零 `O(p²)` 移位循环）完整机**（分别建于 `keep14` = `DIV9 mir=1 spl=7(1)` 与 `M19_FC15_CLEAN` = `M19_INNER9 mir=1`）。
- [`machines/m19_c13_22_boot21.json`](machines/m19_c13_22_boot21.json)：**22 态自启动完整机**（`M19_C13` 13 态去 `E` 核 + **21 步空带自启动 `O@21`**）。
- [`machines/OPN22_0LB_BOOT.json`](machines/OPN22_0LB_BOOT.json)：**22 态 100% 非 `Inner9` 自启动完整机**（基于 `OddPerfect24` 循环空洞核 `OPN12` + 0 额外态统一归约 `O0=0LB` + **40 步空带自启动 `Z@40`**）。
- [`machines/K12_GB24.json`](machines/K12_GB24.json)：**24 态 100% 非 `Inner9` 完整机**（基于 `Kurepa18` 双洞核 `K12_GB15`）。
- [`machines/DIV8_16T_S54_BOOT14.json`](machines/DIV8_16T_S54_BOOT14.json) & [`machines/DIV8_16T_S57_OC85_BOOT14.json`](machines/DIV8_16T_S57_OC85_BOOT14.json)：**54 态（89 外层格）/ 57 态（85 外层格）基于 `DIV8_16T` 的自启动完整机**（复用 `DIV8_16T` 内置 0 代价 `c6` 左移 2 格引擎 + 1 格 **14 步空带自启动 `c7@14`**，`(121, 2)` 仅 47,412 步）。

### 3. 完整研究与障碍报告（[`REPORT.md`](REPORT.md)）
汇总了横跨 `Inner9` 四大家族、6 大独立非 `Inner9` 算法体系（`OPN12`、`K12_CYC`、`LF8_DIV`、Controller-First 独立外环下界、1-Pass 联合除数、破坏复制/二进制/间距一元/埃氏筛/欧几里得 GCD）、`Marker19` / 13 态去 `E` 核家族，以及 **Campaign X（对 Discussion `#9250` `DIV8`/`DIV7`/`STOP`-拼接/`lishuchen` 反向闭包的系统跟进与 287+ 条新精确 CDCL `UNSAT` 证明）** 的排除清单与结构根因诊断。

---

## 本地复现 / Reproduction

### 1. 独立 Python 标准库校验（零第三方依赖）
```bash
python verify_all.py
```
在精确冻结相对纸带语义下复核 `F12_PASS1`、`LF8_DIV`、`K12_CYC`、`DIV8_16T`（`n = 2..300`）及全部 9 台完整工作机（`B(1,2..25)` + `586` 数对含奇合数 `25,35,49,77,91,121` + 空带启动）。

### 2. Lean 4.36.0 严格复编
在 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) 的 `lean/` 目录下（保持锁定 Lean `4.36.0` 与 Mathlib 缓存，勿运行 `lake update`）执行：
```bash
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=131072 /path/to/goldbach18-research-notes/lean/Div8Core16T.lean
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=131072 /path/to/goldbach18-research-notes/lean/F12PairRules18.lean
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=131072 /path/to/goldbach18-research-notes/lean/NonInner9Cores.lean
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=131072 /path/to/goldbach18-research-notes/lean/F13BoundaryAndIso.lean
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=131072 /path/to/goldbach18-research-notes/lean/FastCoreSkeleton.lean
```

---

## 致谢与许可 / Attribution & License

采用 **Apache-2.0** 许可证（见 [`LICENSE`](LICENSE)）。感谢并署名以下 Apache-2.0 公开前置工作：
- Google DeepMind [`cryptids`](https://github.com/google-deepmind/cryptids)（`Goldbach19` by Teruhashisama & Gemini-neon；`Core12` / `CatalanMersenne16` / `Kurepa19` by Daniel Veljjanoski；`Kurepa18` by Alex Gu；`OddPerfect24` by Pascal Ochem / GPT-6.2-Astra / Daniel Veljjanoski）。
- [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) PR `#10349`（`Marscarponetomako`，`Marker19` 与 `Controllers.lean`）、PR `#10822`（`sdasdwcccs`，`M_prim11_ZH`）及 [Discussion #9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250) 中分享 `DIV8`/`DIV7`/`STOP`-拼接/`NEW19`（`xiyveyveyve`）、有限反向前驱闭包剪枝（`lishuchen0625-cyber`）以及语义复核的各位研究者。
