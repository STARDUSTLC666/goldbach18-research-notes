# U4 第四十版 · 例外偶数上哪些数必须保留在最优表里

[37 组最优表的交集](INTERSECTIONS.md) · [一般极值公式](GoldbachAnchorOptimum.lean#L54) · [小素数上的精确平衡](GoldbachAnchorBalance.lean#L91) · [验证范围](anchor-verification.txt) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

[上一版](BEACON.md)在素数表示足够多的偶数上找到了会超标的非主特征。这一版把重点放在剩下的偶数上。即使不假设素数表示很多，只要有一组合格的全特征替换，就能精确拆分该偶数上的主特征最大删除数，并找出所有主特征最优替换都必须包含的一批数。

**核心结论。** 固定 $C\ge0$。对于每个充分大的偶数 $N$，只要至少存在一组全特征可行替换，就有一个只依赖 $C,N$ 的合数集 $W$。设主特征最大删除数为 $M$。每组主特征可行替换 $(D,A)$ 都满足

$$
|D|+|W\setminus A|\le M,\qquad
|A\setminus W|\le M-|W|\le 50\,\frac{N}{(\log N)^2}.
$$

达到 $M$ 时，$W$ 中一个数也不能漏。还可以把 $W$ 本身作为补入表，找到等量的主特征可行删除表。$W$ 同时给出了一个明确的必要删除集。以下的精确公式不涉及对全部素数删除表的搜索。公式中仍有一个合数子集的优化问题。

**U4 仍开放。** 这批约束也适用于潜在的同极值反例，但没有证明存在无穷多个同极值目标，也没有排除无穷多次相等。本版没有给出渐近定理的数值起点。有限样本另用可复算的整数证书处理。

## 1. 记号与极值

令 $P$ 为小于 $N$ 的素数集，从中删去 $D$，补入 $[2,N)$ 内的合数集 $A$，要求 $K=|D|=|A|$。集合 $(P\setminus D)\cup A$ 中不能有两数之和为 $N$，同一元素使用两次也禁止。对所有 $1\le q\le\sqrt N$ 以及所有模 $q$ 的狄利克雷特征 $\chi$，全特征检验要求

$$
\left|\sum_{x\in A}\chi(x)-\sum_{p\in D}\chi(p)\right|\le T,\qquad
T=\sqrt N\,L^C,\quad b=\lfloor T\rfloor,\quad L=\log N,\quad\ell=\log L .
$$

主特征检验只要求上式对各模数的主特征成立。记 $J=N/L^2$、$V=\ell J$、$F=N\ell^2/L^3$。U4 要求全特征可行替换一律满足 $K\ll_C F$。

令 $m_q(A)$ 计 $A$ 中不与 $q$ 互素的元素个数，$\omega(q)$ 计不同素因子数。对一张合数表规定以下[两个条件](GoldbachAnchorPack.lean)。

- 表内没有和为 $N$ 的两数，包括重复使用中点。
- 对每个规定的 $q$，有 $m_q(A)\le b+\omega(q)$。

任一主特征可行替换的 $A$ 都满足这两个条件。反过来，可先要求删除所有不超过 $\sqrt N$ 的素数，所有素数互补对的端点，以及所有与 $A$ 互补的素数，最后任意补足删点。这样每个 $q$ 在删除表中的非互素计数恰为 $\omega(q)$。[回填证明](GoldbachAnchorPack.lean#L103)说明只要必删数量不超表长且有足够的素数，这个办法就能成功。

若 $N$ 上存在任何一组全特征可行替换，旧有的表示数上界加上[对合数表中素数补数的估计](GoldbachAnchorDemand.lean#L66)，把上述必删量控制在 $O_C(F)$。所以同一 $N$ 上所有满足条件且足够大的合数表都可[配上删除表](GoldbachAnchorDemand.lean#L95)，包括新的极值表。此处不要求给出这组全特征替换的构造。

## 2. 一部分直接数格，一部分保留优化

写 $p_0(x)$ 为最小素因子，取

$$
z=\lfloor \exp(L/512)\rfloor^{16},\qquad
u=z^{10},\qquad y=4\sqrt N/L^{C+1}.
$$

令 $G$ 包含 $[2,N)$ 中所有不等于中点且 $p_0(x)>y$ 的合数。把 $x,N-x$ 视为同一格，格号为 $j(x)=\min(x,N-x)$。令 $S=\{j(x):x\in G\}$。只要一端属于 $G$，这格就计一次。

在其余合数中保留下面的[候选范围](GoldbachAnchorDepth.lean)，记为 $U$。以下两条满足其一即可。

1. $p_0(x)\le u$。
2. $x\notin G$ 且 $N-x\notin G$。

足够大时 $u\le y$。第一条允许保留一些与 $G$ 互补的合数，这是极值拆分中要专门处理的冲突。令 $R$ 为 $U$ 内满足第 1 节两个合数条件的最大表长。则

$$
\boxed{M=R+|S|}.
$$

这个等式先对只看合数的最大值成立。对满足开头存在性条件的 $N$，它也是[真实的主特征最大删除数](GoldbachAnchorOptimum.lean#L54)。

对任一主特征可行补入表，记 $I=\{j(x):x\in A\setminus U\}$。由于 $I\subseteq S$，且 $A$ 不能在同一格取两端，得到[精确差额](GoldbachAnchorCount.lean#L43)

$$
M-K=|S\setminus I|+\big(R-|A\cap U|\big).
$$

特别地，漏掉一格必须损失至少一个删点。格子被 $U$ 中的元素占用时，这个元素只在 $A\cap U$ 中计数。它不算填上了 $I$ 中的一格。

### 为什么两部分的极值能够同时达到

- **先限制小素因子的占用。** 对参数 $a=C+2$ 和 $C+1$，依次取一段素数 $r$，范围为 $\sqrt N/(4096L^{a+1})<r\le\sqrt N/(32L^{a+1})$。每行研究 $rs$，其中 $s>\sqrt N$ 为素数，且 $rs\le N/2$。扣除互补冲突后仍有[足够多的行](GoldbachAnchorHoles.lean#L42)。重填时先移除含有不超过 $4096L^{a+1}$ 的素因子的条目。此时每个能检测到新条目的模数至多涉及其中一行。若小素数 $p\le32L^{a+1}$ 原有 $m_p$ 个倍数，模 $rp$ 的约束保证每行至少可以增加 $m_p-1$ 项。由[同时换表](GoldbachAnchorGain.lean#L32)及最优性，新增总数不能超过移除总数。两次使用后得到[上限 1](GoldbachAnchorTiny.lean#L56)。重填用到的位置也适用于剩余范围 $U$。
- **把小素因子的冲突移走。** 对任一 $r\le u$ 的素数，可用一个新的 $rs$ 替换表中某个 $r$ 的倍数，其中 $s$ 是大于 $\sqrt N$ 的素数。要求 $rs$ 的补数有不超过 $z$ 的素因子，并且不会撞上表中已有数。对 $s$ 与 $N-rs$ 做[两余数筛](GoldbachAnchorSieve.lean#L91)后，结合[逐项计数](GoldbachAnchorRoom.lean#L57)证明这种[替代品存在](GoldbachAnchorSupply.lean#L19)。替代品只会使用原条目已经占用的模数。由此可选定一张[整理好的剩余最优表](GoldbachAnchorResidual.lean#L71)，长度仍为 $R$。
- **任意选择每格的一端。** 从 $G$ 中每格取一端，任意选择均可与上述同一张剩余表合并。若一个模数含有新条目的素因子 $p>y$，它的其他素因子都很小，各至多占用一项。合并表中所有被 $p$ 整除的数，除以 $p$ 后都为素数，所以个数至多 $\pi(N/y)\le b$。整理剩余表的步骤在这里保证不会遗漏合数余因子。详见[合并引理](GoldbachAnchorMerge.lean#L61)和[共同构造](GoldbachAnchorOptimum.lean#L18)。

## 3. 必须出现的元素

定义

$$
W=\{x\in G : N-x\ \text{不是最小素因子大于}\ u\ \text{的合数}\},\qquad
D_*=\{p\in P:N-p\in G\}.
$$

$W$ 中每个数在对应格中只有自己能进入 $A\setminus U$。不同的这类数占用不同的格。若 $p\in D_*$ 没有被删除，其互补的 $N-p$ 就不能补入。因此[两个缺项上界](GoldbachAnchorForced.lean#L79)分别为

$$
|W\setminus A|\le M-K,\qquad |D_*\setminus D|\le M-K.
$$

同一个缺格可能同时导致两边缺项，这两个下界不能直接相加。达到最大值时两边均必须包含上述集合。$W,D_*$ 是可预先列出的必要子集，这里没有声称已经列出一般情形的全部必选项。

[剩余表长度](GoldbachAnchorMass.lean#L18)至多 $48J$，而 $G\setminus W$ 由[双余数筛](GoldbachAnchorMass.lean#L44)控制在 $O_C(F)$。因此 $M-|W|\le50J$，对充分大的偶数有

$$
|W|=(4(C+1)+o(1))V.
$$

证明使用了第 38 版行容量的首项，见[下界](GoldbachAnchorFinal.lean#L59)和[上界](GoldbachAnchorFinal.lean#L67)。在有全特征可行替换的目标上，$W$ 自身[可通过主特征检验](GoldbachAnchorFinal.lean#L76)。

### 小素数上还有精确的等量约束

对每组达到主特征最大值的合法主特征替换，仍在上述存在性条件下，有以下结论。

- 每个不超过 $32L^{C+2}$ 的素数 $p$ 恰好整除 $A$ 中一个数。这个数不含另一个不超过 $u$ 的素因子。若 $p$ 从未使用，去掉模数的 $p$ 部分就能看出还有一个空额度。若该数含有另一个这样的素因子，可沿另一个因子换成新数，让 $p$ 空出来。两种情况均可再增一项，见[唯一性与隔离](GoldbachAnchorUnit.lean#L74)。
- 对每个 $p\le32L^{C+1}$，还必须有 $p\in D$。于是模 $p$ 的主特征检验差严格等于零。证明从[已填满的素数行](GoldbachAnchorSaturate.lean#L79)中选一行 $r$，使 $r$ 不整除那个唯一的 $p$ 倍数。模 $rp$ 上出现了 $b+2$ 个非互素数，故 $r,p$ 均必须在删除表中。见[精确平衡](GoldbachAnchorBalance.lean#L48)。

## 4. 还缺什么

要把上版同极值现象推广到无穷多个偶数，必须找到通过全部非主特征检验、包含上述必选项、填满 $S$ 且剩余部分也最优的替换。[精确判据](GoldbachAnchorOptimum.lean#L71)给出了后两个条件的等价性。仅仅构造出满足这些条件的主特征表，尚不足以推出这种推广。

另一个足够否定 U4 的条件是对固定 $C$，有无穷多个偶数各有一组全特征可行替换满足 $|A\cap W|\ge J$。[该条件推论](GoldbachAnchorFinal.lean#L90)已通过 Lean。仍未知是否存在这样的无限子列。

## 5. 复核

[复核脚本](verify_anchor.py) · [定理公理报告](anchor-axioms.txt) · [内核重放](anchor-kernel.txt) · [校验清单](anchor-SHA256SUMS)

在 PowerShell 中把 `$src` 替换为实际 `lean` 目录。前 3 条 Python 命令核对源码与数值证书，需 Python 3.11 或以上版本，整数验证另需 NumPy。最后一条在已有 Lean 4.36.0 和指定 Mathlib 环境的项目根目录运行。研究分支直接检出时，给 `verify_anchor.py` 追加 `--openai-lean`，指向[选定版本](OPENAI-REVIEW.md)的上游 `lean` 目录。离线包已附所用的 35 份依赖。

```powershell
$src = 'E:\U4\lean'
py -3.13 -B "$src\verify_anchor.py" --static
py -3.13 -B "$src\audit_anchor.py"
py -3.13 -B "$src\check_anchor.py"
py -3.13 -B "$src\verify_anchor.py" --kernel
```

`--kernel` 从第 38 版环境出发重放第 39 版接入的 20 个模块和本版 24 个模块。完整脚本默认重建 117 个构建模块。本地本轮复用上版 93 个已经核对的模块，重新编译了本版 24 个模块。证明不使用第 24 版外部哥德巴赫平均定理，也没有假设广义黎曼猜想。
