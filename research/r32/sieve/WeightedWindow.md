# 重合禁类的下界修正

设 $P$ 为不超过 $d$ 且至少为 5 的素数集合，记
$$W(d,n)=\prod_{p\in P,\ p\mid n}\frac{p-1}{p-2}.$$
该量正是 `Gold28.pruneWeight d n`。对任意满足 `Actual.Good d w` 的步长，在 $s+wi$、$0\le i<m$ 中，先取各模数 $p\in P$ 下同时避开 $0$ 和 $n\bmod p$ 的全部指标，记作 $S$。若 $p\mid n$，当前集合的所有指标都落入 $p-1$ 个非零余数类。补删其中命中最多的一类后，剩余基数至多是补删前的 $(p-2)/(p-1)$。在当前集合上逐个选择，所以没有假设不同素数独立。

处理完后得到集合 $T$，有 $W(d,n)|T|\le |S|$。每个模数的第二禁类均非零，不重合时原来的第二禁类保持不变。中国剩余定理将它们合为一个参数。归纳还保留所有避开所选禁类的原指标，因此对应的 `Actual.idx` 包含于 $T$。由 `Actual.counts` 的下界得到

$$W(d,n)\,\mathrm{tally}(\mathrm{levels}(d),m,\mathrm{false})\le |S|.$$

`Gold32.weighted_progression` 证明上式。`weighted_class` 在长度 $6m$ 的窗口中指定允许的模 6 类，`weighted_window` 在偶数目标下选取一类，`weighted_double` 在 $3\mid n$ 时合并两条不交的数列使下界加倍。这里统计通过指定深度真除数筛的候选加数，使用更严格的 `Frontier.Clear` 条件，未推出两侧都是素数。

按 `order.txt` 用 Lean 4.36.0 严格编译。两模块末尾的公理审计仅列标准三项。
