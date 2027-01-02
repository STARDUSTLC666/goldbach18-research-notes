### Quick16 的 200 步界对任意初带成立，外加一个 186 步的方向判据

感谢 [NidoSen 的 Quick16](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415) 和 [CannonWWW 对复用 Q 状态的测试](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20998156)。我们在 Lean 中验证了两条可以用来排除候选表的条件。两条的假设不同，都允许任意预写纸带。

1. **状态历史完全自由，比较写入位和方向。** 取 Quick16 从空带出发的前 200 次动作。任何留有缺项的至多 16 态二符号机，即使从某个中间时刻才开始模仿，只要连续复现这段动作，就必须有 16 个状态，必须在这段中用遍 31 条指令，并在紧接着的读取处真停机。第 201 步的动作没有任何限制，仍然无法执行。匹配 199 步后继续运行则有显式实例。若从空带先运行 k 步再接入，由网站的反例界和 4 至 1380 的分解证书得到 k ≥ 489。交换位、镜像方向都不改变这条限制。
2. **写入位自由，比较方向并固定状态映射。** 要求候选机在第 0 至 186 时刻的状态始终是参考状态在同一个映射下的像。仅需 186 次移动方向一致，就能证明映射为单射，像中 16 个状态的 32 条指令全有定义，且后继仍在其中。即使外部还有更多状态，也无法从这组状态到达停机格。允许合并状态但不拆分状态的尝试可以用此判据。

另有四段互不重叠的动作串，各自都要求用满 32 个表项。保留停机格时，Quick16 的前 2800 步与任何可执行动作串之间的编辑距离至少为 4。这里计数的是单步插入、删除或替换，同一条表项可以反复触发。

[200 步与编辑下界](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm16-forced104) · [时间界证明](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/main/research/tm16-forced104/src/Site.lean) · [186 步与同步表](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm16-control104) · [前轮 Gate17 真停机证明](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/12547c26b9c1433652d05cdea2b31a6b7a58ed44/research/tm17-quickgate103b)

构造方面，[16 态双标记判定机](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm16-switch104)可以输出素数对，[16 态带上计数机](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm16-ticks104)可以依次留下所有有序分解。两者都需要外部预置输入。16 态全零带真停机目标仍待解决。
