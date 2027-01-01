# Quick16 从空带按序报告全部偶数反例

[NidoSen 的 Quick16](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415) 在全零双向带上运行，首个信号可以读出最小的强哥德巴赫反例。这次继续分析了**发出信号以后**的行为。

**新结论**　每个大于等于 4、无法写成两个素数之和的偶数，都会恰好被报告一次。所有报告按数值严格递增。即使以前出现过反例，机器仍会恢复到下一行，继续逐个检查更大的偶数。这些全称结论不预设反例存在，也不预设反例有限。

还有两个独立结论。无论强哥德巴赫猜想真假，这张表从全零带出发，都不会重复完整的读头相对配置。另外，仅把表中的任意一个或多个动作改成未定义，同时保留其余动作，必然违反网站要求的停机时界。

**适用范围**　表中 32 个转移全部有定义。信号由外部观察者识别，机器自身不会停机。[网站的 16 态真停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search) 仍未由此解决。本结果也没有证明强哥德巴赫猜想。

## 表与读数

A 至 P 对应 0 至 15，初态 A。每段先读 0 后读 1。表沿用 NidoSen 原表，相比 [R97](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/7691dc7e02841497ff5da6d5859bf2b79b62f804/research/tm16-signal97) 仅将 P1 从 0LC 改成 0LM。

```
1LF1LG_0RK1RB_0LA1RC_0RC1LO_0LJ0RO_1RF1LM_0LH0LG_1LI1LH_0RB0RL_0RJ0RO_0RN0RD_0RF1RL_0RC1LG_1RN1RC_1LP1RO_0LE0LM
```

执行 t 步后，如果状态为 12 且读头下和右邻两格同为 0，就记一次信号 M00。以读头为原点，向右为正。此时全带上恰好在整数位置 2 ≤ i < n 写有 1，其余均为 0。该 n 就是这次报告的反例。所有信号时刻都满足

```
(n + 1)² + 301 ≤ 2t
```

## 为什么信号后能继续

以下字母使用 [dukedomlyx 的 17 态原表](src/TmGoldbach17BlankSearch.lean) 命名。原表的 O 被并入 M。O1 后的 B0、C1 两步可以省去，等价于一次 M1。原 M 与 O 的入口右邻分别为 1 和 0，压缩过程中可以证明不会多报。分行时选在原 B0、C1 之后的 G 状态，避免把一个压缩动作从中切开。

1. 当第 n 行耗尽，原机在 O0 停机。Quick16 到达 M00，先用 M0 右移到 B。这里恢复到 17 态参考语义，再执行 34 个参考步骤，就到达左项 2 通过试除的位置，右项为 n。这里的 34 计的是参考机步数。
2. n ≥ 8 且为偶数，必为合数。右侧试除因此失败，回卷到一个固定形状。再走 17 个参考步骤后，P 从左到右越过 n 个 1。接下来的 P0、Q1、O1 恢复下一行的分拆 (n,2)。正常找到素数对也到达同一行。
3. 于是每行都从一个 G 截面走到下一个 G 截面。两者之间的左闭右开区间，在反例行恰有一个 M00，在其他行一个也没有。全零启动的前 175 步无信号，第 175 步到达 n = 8 的截面。4 和 6 分别由 2+2、3+3 排除。
4. 行首 G 和 N 的两段扫描保证，换行或发出信号之前，至少要经过 2n 个 Quick16 步。对前面的行求和就得到上述时界。随着截面推进，读头左侧任意远处都出现过 1。若有一次完整配置重复，此后所有配置都在有限前缀内出现过，与这个事实矛盾。

## 只删动作为什么不行

在完整的 Quick16 上，从 t = 0 到 t = 185 的各个时刻，下一条待读的指令合计覆盖全部 32 个表项。这里 t 只统计**已经执行的有定义转移**，初始时刻 t = 0，遇到缺失指令不再加一步。

如果删除任意非空一组动作，修改后的机器在第一次读到被删动作前始终与原机一致。于是必存在 t ≤ 185 使它停机。网站要求此时存在 4 ≤ n ≤ 2t+4 的偶数反例，而 2t+4 ≤ 374。Lean 用一份 186 项的素数对证书逐个排除了 4 到 374 的偶数。因此这里排除的是**全部只删动作的变体**，共 2³²−1 种。若还重写了其他转移，证明不再适用。

## Lean 入口

所有新增定理都在 `QuickStream` 命名空间。原始 17 态程序和证明保持原样，来源见 [NOTICE](NOTICE)。

| 文件 | 主要定理 |
|---|---|
| [StreamCore](src/StreamCore.lean) | `restart` 证明参考机从信号后第一步恢复下一行 |
| [StreamSim](src/StreamSim.lean) | `compressed` 证明到安全截面的压缩路径，中间无误报 |
| [StreamRows](src/StreamRows.lean) | `resume`、`succeed`、`exhausted` 将各段落实到 16 态运行 |
| [StreamWindow](src/StreamWindow.lean) | `windows` 逐行给出信号时刻与正确读数 |
| [StreamBoot](src/StreamBoot.lean) | `bootTime` 精确核对初始 175 步 |
| [StreamCost](src/StreamCost.lean) | `travelCost`、`alertCost` 证明每行两段扫描的耗时下界 |
| [StreamClock](src/StreamClock.lean) | `clock`、`Clock.enumerates` 给出全轨迹上所有信号的充要条件 |
| [StreamResult](src/StreamResult.lean) | `decode`、`exactly`、`order` 分别证明无伪信号、逐个唯一、严格有序 |
| [StreamNoRepeat](src/StreamNoRepeat.lean) | `injective` 证明任意时刻的完整配置互异 |
| [StreamDeletion](src/StreamDeletion.lean) | `Deletion.coverage`、`Deletion.forced`、`Deletion.violates` 证明 32 表项覆盖、必在 185 步内停机、违反时界 |

## 复验

使用 Lean 4.36.0 与配套 Mathlib，确保 `lean` 和 `leanchecker` 位于 PATH。若通过已有 Mathlib 项目设置依赖路径，可在该项目根目录执行 `lake env bash /本目录的绝对路径/check.sh`。或在已含 Mathlib 的 LEAN_PATH 下运行以下命令。

```sh
sha256sum -c SHA256SUMS
bash check.sh
```

脚本在本目录建立临时目录，按 [order.txt](order.txt) 顺序重编全部模块，逐个执行 `leanchecker --verbose`，退出时删除临时目录。主体核验记录见 [logs/modules.log](logs/modules.log)，补充模块见 [logs/deletion.log](logs/deletion.log)。

[独立绝对坐标模拟](audit.py) 可用 `python3 -B audit.py` 运行。它比对正文与 Lean 的表格，核查 175 步启动、32 个动作的首次读数，以及从 8 到 100 的人工 M00 带形如何进入下一行。这些人工输入仅用来检验恢复过程，不能据此断言空带会出现信号。[运行记录](logs/audit.log)。
