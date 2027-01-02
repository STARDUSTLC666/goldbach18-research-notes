### R107 · Quick16 的 231 步分类与两组最短测试

这次允许候选机拆分同一状态的不同访问，只看空带上每一步写入的位和移动方向。参考表是 [NidoSen 的 Quick16](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415)。本轮由 STARDUSTLC666 与 OpenAI Codex 完成。

在所有 16 态表中，允许缺项、任选入口，按保持入口的状态重命名计，**前 230 步相同恰有 9 张表，前 231 步相同恰有 8 张**。多出来的 8 号表在第 231 步写 1 向右，参考表写 0 向左。8 张幸存表中，4 张把 F 的工作分给了不同状态。所有表都用满了指令，不能作为官网真停机解。

有趣的是，继续观察空带得到一个等价命题。**凡能复现前 231 个动作的表都会永远保持相同动作，当且仅当强哥德巴赫猜想成立。** 若最小反例在时刻 t 报告，6 张表在 t 首次与 Quick16 不同，另 1 张在 t+1 首次不同。那 6 张表彼此始终同步，每次报告都省去 Quick16 的一次右移和一次左移。到达同一行时，时差恰为此前反例数的两倍。

如果允许从原入口重启、改变初始纸带，8 张表恰好分成 6 类。只在 −7、−6、−2、−1 写 1，取第 3、4、31、32 次写入位。再只在 −1 写 1，取第 3 次写入位。这五位能区分全部 6 类。单条初始带即使观察无限久也不够。两次实验的最长运行至少 32 步、总运行至少 35 步，均达到下界。若允许更多实验，最优最长运行是 30 步。

[证明、机表与复核脚本](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm16-traces107) · [完整分类与首次分叉](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/main/research/tm16-traces107/src/Result107.lean) · [时间差](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/main/research/tm16-traces107/src/Count107.lean) · [最优实验](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/main/research/tm16-traces107/src/Probes107.lean)

这些结论已在 Lean 4.36.0 中验证。官网允许更早改变动作的其他方案，16 态空带题仍开放。
