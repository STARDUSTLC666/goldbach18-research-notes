# R103 · Quick16 的五种单比特读法

只看读头向左还是向右，能否知道一台 16 态机在什么时候报告了强哥德巴赫反例，还能读出具体数字？对 [NidoSen 的 Quick16](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415)，答案是肯定的。

**在全零双向带上记录每步的移动方向。每看到一次 `RRLLRLLR`，以其中第 5 个动作为时刻 t。自 t+35 起数连续向右的次数，遇到第一次向左时停止计数。次数加 1 就是反例 n。** 全部反例严格从小到大出现，每个恰好一次。若没有反例，方向串里永远不会出现这个模式。

这也适用于其余四种单比特记录。下面的结论均有 Lean 全称证明，不假设反例存在，也不假设反例个数有限。

**边界**　Quick16 的 32 个动作都有定义。判据供外部观察者使用，不让图灵机自身停机。没有完成[网站的 16 态真停机任务](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)，也没有证明或否证强哥德巴赫猜想。

## 统一解码规则

时刻 0 是初始配置。时刻 u 的动作在执行完 u 步后选取。表中每行单独使用，观察者每步只取一位。若模式起于 s，则按表得到 t。从 **t+35** 起，在同一记录中数连续的 1，记为 L，直到首次读到 0。方向用右移为 1、左移为 0。

| 记录的位 | 模式 | 报告时刻 t | 反例 n |
|---|---|---|---|
| 读入的符号 | `00001100` | s | L+1 |
| 写入的符号 | `0001100` | s+6 | L+1 |
| 移动方向 | `11001001` | s+4 | L+1 |
| 重编号后的状态最低位 | `101` | s+1 | L |
| 选中动作的标签 | `00` | s+1 | L |

读入位还有一种不需要等到报告以后的读法。若读到 `0000011010`，最后一位恰是报告时刻 t，同样从 t+35 起取 L+1。写入位的七位模式也在 t 结束。

每次匹配都有一个偶数反例 n 满足 **(n+1)²+301 ≤ 2t** 和 **n ≤ 2s+4**。先确认模式，再读数，需要等到计数结束才能知道 n。

## 表、编号与动作标签

原表按 A 到 P 编为 0 到 15，从 A 出发。每组前后两段依次用于读 0 和读 1。动作标签只给原表的 **A1、M0、P1** 标 0，其他 29 个动作都标 1。这里的字母使用以下原表编号。

```
1LF1LG_0RK1RB_0LA1RC_0RC1LO_0LJ0RO_1RF1LM_0LH0LG_1LI1LH_0RB0RL_0RJ0RO_0RN0RD_0RF1RL_0RC1LG_1RN1RC_1LP1RO_0LE0LM
```

若使用状态最低位，依次将原状态 0 到 15 改名为 `0 2 1 4 3 6 8 10 5 7 12 9 14 11 13 15`。跳转目的同步改名，纸带与移动完全不变。重编号后的直接可用表如下。

```
1LG1LI_0LA1RB_0RM1RC_0LH0RN_0RB1LN_0RC0RJ_1RG1LO_0RH0RN_0LK0LI_0RG1RJ_1LF1LK_1RL1RB_0RL0RE_1LP1RN_0RB1LI_0LD0LO
```

原表的报告条件为状态 M、当前格与右邻格同时为 0，记为 M00。R102 已证明这些报告恰好依次枚举全部反例。新的解码证明把各个模式与 M00 逐时刻对齐。报告 35 步后，机器进入一次向右扫描，依次读 n−1 个 1，再读 0。此时状态 C 持续 n 步，之后进入 A 读 1。由此得到两种计数公式。

## 最短性的准确范围

限定在固定通道上使用**包含 t 的连续窗口**，判据只看窗口的内容，t 在窗口中的位置固定，不依赖绝对时刻。若有反例，上述五个模式的长度 8、7、8、3、2 分别达到这一范围的最短值。无条件证明的是，更短的判据如果保证每次触发都对应真正的 M00，就永远不会触发。若没有反例，永远不触发也会与空的报告集一致。没有对任意长历史或预先处理过的其他记录给出下界。

- 读入、写入和方向三条记录中，每个可能出现在报告附近的更短窗口，在全零带前 433 个时刻里都已出现过。那些时刻均无报告。
- 所有相邻的完整状态对都能在前缀中找到，全部 32 种动作也都能找到。因此只看两个相邻状态或只看一个动作，连更宽松的带时间界判据也无法触发。
- 若在时刻 t 同时读完整状态和一个相对坐标 j 的纸带符号，即使允许 j 为任意固定整数，也不能准确识别 M00。对每个假定的报告和 j，都能构造一个无报告时刻，在两项观测上完全相同。证明使用逐行试除，在 M 状态下构造向右任意长的连续 1 段。

## Lean 入口与复验

新增文件位于 `src/One*.lean`，主要命名空间为 `QuickStream.Wire`。

| 文件 | 主要内容 |
|---|---|
| [OneWire](src/OneWire.lean)、[OneEdge](src/OneEdge.lean) | 状态重编号、动作标签，最短性所需的 `noPair` 与 `noAction` |
| [OneRun](src/OneRun.lean) | `payload` 证明第 35 步开始的读数 |
| [OneLocal](src/OneLocal.lean)、[OneCert](src/OneCert.lean)、[OneFrame](src/OneFrame.lean) | 对未知格分支，核验局部轨迹，并把模式与真实双向带运行对齐 |
| [OneCodec](src/OneCodec.lean) | `Decoder.atEvent`、`exactPackets`、`ordered`、`anyEvent` 统一证明正确性、唯一性、顺序和存在性 |
| [OneEarly](src/OneEarly.lean)、[OneTight](src/OneTight.lean) | `tight` 证明三个原始通道的短窗口限制 |
| [OneSite](src/OneSite.lean) | `QuickStream.Site.impossible` 排除状态加一个任意固定位置符号的同步判据 |

使用 Lean 4.36.0 及配套 Mathlib，令 PATH 中包含 lean 和 leanchecker，并设置可用的 LEAN_PATH。在本目录执行以下命令。已有 Mathlib 工程也可通过 `lake env bash /本目录的绝对路径/check.sh` 运行核验脚本。

```sh
sha256sum -c SHA256SUMS
bash check.sh
python3 -B audit.py
```

[脚本](check.sh)在临时目录按 [order.txt](order.txt) 重编并逐个重放模块。本次新增十个模块在既有 R102 构建上逐个编译、重放，见 [R103 日志](logs/r103.log)。未改动的依赖源码和先前的 [R102 主体日志](logs/r102-modules.log)、[删表日志](logs/r102-deletion.log) 一并附上。来源与许可见 [NOTICE](NOTICE)。

[独立复算](audit.py) 另用 Python 检查表、全零带前缀、短窗口和 258 个合成输入，[输出在此](logs/audit.log)。合成输入仅模拟报告附近的局部形状，不代表发现了任何反例。
