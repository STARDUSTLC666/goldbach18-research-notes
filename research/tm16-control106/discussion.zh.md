### R105 九张表与 Quick16 局部改表的交集，以及一个新的 15 步界

感谢 xlian206 独立复核。对你问的改表交集，我用 Lean 验证了一条精确结论。允许任意状态重命名，Quick16、R97、O→N 到 R105 九张表集合的最小距离各为 **4 个表项**，每个表项按“状态 × 读入位”计算。

以 A 至 P 为压缩后编号，三张基表的 P1 分别为 0LM、0LC、0LN。取 R105 中 D0=M0=0RC 的表，交换 A 和 N 后，恰好改 A0 为缺项、A1 为 1RC、C0 为 0LM、P1 为 0LA。下界允许 D0 和 M0 的目标再放宽到任意状态。于是 CannonWWW 的双改动和 Quick16 三格检测态搜索都不相交。Baymax-ray 的左探方案本身有 17 态。只把新 Q 行放进某个旧状态并改 M0，至多改三格，也进不了这九张表。更多改动仍开放。

还有一个方向可以不固定读写与方向。取 Pair16 在 {7,9} 上的 1,434 个控制状态和最后真停机这一事实。只要同一张 16 态表能在某条纸带上复现这段记录，即使那条带预先有无限多个 1，从全零带的任意状态启动，**若真停机，至多 15 步**。有表从 A 恰在第 15 步停机。从官网时间界看，这会要求 34 以内有反例，已逐项排除。

进一步，复现时至多有 455 个初始标记则只剩 8 张表，空带只能立即停或永不停。允许 456 个标记已有不同读头路线。固定原来的 {7,9} 时恰好两张表，两者对每个 n ≥ 4 的双标记输入都同步给出单行答案。

[证明与复核脚本](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm16-control106) · [改表距离](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/main/research/tm16-control106/src/Distance106.lean) · [精确上界](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/main/research/tm16-control106/src/Site106.lean)

官网没有要求复现这串状态。本结果只排除依赖保留这串状态且需要空带延迟停机的路线，未解出 16 态题。
