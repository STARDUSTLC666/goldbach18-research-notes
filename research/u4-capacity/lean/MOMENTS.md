# U4 第十四版 · 用补数的约数个数缩小剩余问题

[Goldbach.tech 现行 U4](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [第十三版笔记](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/c1f469bde12835c4d9dbe83b8ed4b08ed77fcf94/research/u4-capacity/note.md) · [原研究 PR #16369](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/16369)

**进展**　对每个合格替换，约数特别多的补数已经可以整体剔除。以前的归约为每个剩余补数保留了 $(\log N)^4$ 的约数上限。现在可以把上限降到 $(\log N)^{1.89}$ 以下。这一步同时适用于删除和新增两侧，无需覆盖假设或广义黎曼猜想。

**仍待证明**　约数上限约束的是单个补数。约数较少的补数仍可能对应很多可恢复删除。现行 U4、渐近哥德巴赫和强哥德巴赫猜想均未在这里得到证明。

## 1. 问题与结论

固定 $C\ge0$。从小于偶数 $N$ 的素数中删去 $D$，添入 $A\subseteq [2,N)$ 中的合数。两集合等大，替换后的集合里没有两个数的和为 $N$，包括重复使用同一个数。对每个 $1\le q\le\sqrt N$ 的每个狄利克雷特征 $\chi$ 要求

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le \sqrt N(\log N)^C .
$$

记 $S=D\cup A$，$L=\log N$，$\ell=\log L$，$G=N\ell/L^3$，$V=LG$，$F=\ell G$。对 $x>0$，$\tau(x)$ 表示正约数个数，$\omega(x)$ 表示不同素因子的个数。U4 的目标是对所有充分大的偶数、所有这类替换证明 $|D|\ll_C F$。

### 约数总数

对每个固定实数 $s\ge0$，[TauMoment.full](GoldbachTauMoment.lean) 给出

$$
\sum_{n\in S}\tau(N-n)^s \ll_{C,s} G\,L^{2^s}. \tag{1}
$$

取 $s=1/\log 2$，则 $2^s=e$。令

$$
r_*=e\ell-\log\ell,\qquad
T=2^{r_*}=\frac{L^{e\log2}}{\ell^{\log2}}.
$$

每个 $\tau(N-n)\ge T$ 的元素对式 (1) 的贡献至少为 $L^e/\ell$。因此

$$
\#\{n\in S:\tau(N-n)\ge T\}\ll_C F. \tag{2}
$$

[TauCut.upper 和 TauCut.shape](GoldbachTauCut.lean) 还验证了 $T<L^{1.89}$，因为 $e\log 2\approx1.88417$。这比只计算不同素因子的结果更强。例如 $3^{10}$ 只有一种素因子，却有 11 个约数。对任意 $x>0$，有 $\tau(x)\ge 2^{\omega(x)}$，所以在 $\tau(x)<T$ 时也有 $\omega(x)<r_*$。

### 不同素因子的个数与分布

[PrimeCount.upper](GoldbachPrimeCount.lean) 对任意固定 $T_0\ge1$，同时对 $1\le t\le T_0$ 和任意实数 $r$ 给出

$$
\#\{n\in S:\omega(N-n)\ge r\}\ll_{C,T_0}G\,\exp(t\ell-r\log t). \tag{3}
$$

取 $t=e$，在 $r=r_*$ 处得到 $O_C(F)$，在 $r=e\ell$ 处得到更小的 $O_C(G)$。这里没有给所计素因子加大小限制。

更一般地，固定 $H\ge0$。给不超过 $N$ 的各个素数赋权 $0\le b_p\le H$，可以在看过整组替换后选择。令

$$
B_b(x)=\sum_{p\mid x} b_p,\qquad
\mu(b)=\sum_{p\le N}\frac{\exp(b_p)-1}{p-1},
$$

两个和都只对素数求和。[SwapMoment.full](GoldbachFullMoment.lean) 证明

$$
\sum_{n\in S}\exp B_b(N-n)\ll_{C,H} V\exp\mu(b). \tag{4}
$$

式 (1) 和式 (4) 的左侧都包含整组替换。对比单个元素达标，下面的推论只需一组元素的平均值达标。

### 按出现频率选择权重

任取非空子集 $U\subseteq S$，记 $\rho_p=|\{n\in U:p\mid N-n\}|/|U|$。由式 (4) 和指数函数的凸性，

$$
|U|\exp\left(\sum_{p\le N}\left[\rho_p b_p-\frac{e^{b_p}-1}{p-1}\right]\right)
\ll_{C,H} V .
$$

[Empirical.optimal](GoldbachOptimize.lean) 验证逐项最优的权重为

$$
b_p=\begin{cases}
0 & (p-1)\rho_p\le1,\\
\min\{H,\log((p-1)\rho_p)\} & (p-1)\rho_p>1.
\end{cases}
$$

把此时括号内的总和记为 $I_H(U)$。若 $I_H(U)\ge\ell-\log\ell$，则 $|U|\ll_{C,H} F$。这个推论允许 $U$ 和权重同时依赖替换，每个 $p$ 的贡献是相对于 $1/(p-1)$ 的偏高频率。它没有要求素因子相互独立。

## 2. 剩余问题的精确表述

记

$$
D_0=\{d\in D:N-d\ \text{不是素数且}\ N-d\notin A\}.
$$

这些素数可以一起放回而不产生和为 $N$ 的数对。所有检验和计数继续使用原替换。此前已经证明 $|D\setminus D_0|\ll_C F$。由式 (2)，[TauReduction.exact_free](GoldbachTauReduction.lean) 验证现行 U4 等价于证明

$$
\#\{d\in D_0:\tau(N-d)<T\}\ll_C F \tag{5}
$$

对每个固定 $C\ge0$ 和所有充分大的偶数、所有合格替换成立。反向只用两个已知上界和集合并的计数。

还可以沿用[旧版的区间归约](GoldbachWindow.lean)。固定整数 $k\ge1$，按原定义取允许的素数表和常数。对旧集合 $R'_{K,B,k}$ 再要求 $\tau(N-d)<T$，得到 $R$。代码中的定义为 [TauReduction.residual](GoldbachTauReduction.lean)。它保留原有的可恢复性、相应同余类计数、补数大小以及中间素因子条件。对每个固定的 $H\ge0$，只需处理满足以下限制的 $R$。

$$
\text{对每个 } U\subseteq R,\quad 2|U|\ge |R|
\quad\Longrightarrow\quad I_H(U)<\ell-\log\ell .
$$

如果某个至少占一半的子集违反限制，式 (4) 的推论已经给出 $|R|\le 2|U|\ll_{C,H}F$。空集可直接略去。[RemainingCapacity.exact_remaining](GoldbachRemaining.lean) 在 Lean 中保留了旧归约中各常数、素数表和替换的全部量词，验证了双向等价性。

取 $s=0$ 代入式 (1)，对整个集合只得到 $O_C(V)$。这个上界比 $F$ 多出 $L/\ell$。对于约数较少且各素因子频率都较分散的情形，以上推论尚不足以补上这一差距。$L/\ell$ 是这两条上界之比，不能用来估计解题进度百分比。

## 3. 证明中如何控制误差

**从同余类得到同一个可用子集。** 令 $X=\lfloor N^{1/16}\rfloor$。任给固定的非负整数 $a$，可以在 $S$ 中保留同一个子集 $S_0$，使

$$
|S\setminus S_0|\le\frac{12N}{L^{4+a}},\qquad
\varphi(m)\,\#\{n\in S_0:m\mid N-n\}\ll_{C,a} V
\quad(1\le m\le X).
$$

先保留新增侧靠近平方根的半素数，再去掉落在删除数超过该参考数两倍的同余类里的删除。对总误差求和。为得到额外的 $L^{-a}$，只需加宽参考半素数的取值范围。见 [CleanRows.coverage](GoldbachCleanRows.lean) 和 [WideRows.clean](GoldbachWideRows.lean)。最后由高阶约数矩和柯西不等式把遗漏项加回去，$a$ 可以依赖固定的矩阶或权重上限。

**把所有素因子的贡献放到可用的模数内。** 对任意 $1\le x\le N$，按从小到大的顺序取不同素因子，使前段的乘积 $m$ 尽可能大且 $m\le Y=\lfloor N^{1/32}\rfloor$。设有 $j$ 种不同素因子未取。[PrimePrefix.select](GoldbachPrefix.lean) 给出

$$
j\log p\le L\quad(p\mid m),\qquad jL/32\le j\log m+L .
$$

第二式来自下一个素数会使乘积越界，以及它的 $j$ 次方不超过 $N$。若 $j=0$，两式仍成立。记 $c=32(H+1)$，把 $j\log p\le L$ 的素数的权重提高 $c\,j\log p/L$，其他素数保持不变。前段获得的增量至少为 $(H+1)j-c$，未取部分至多损失 $Hj$。所以原指数权重可由前段的新权重乘以 $\exp(c-j)$ 控制。

把加权乘积按平方自由约数展开，每个出现的模数都不超过 $Y$。由 $\sum_{p\le z}\log p/p\ll\log z$，提高权重引起的欧拉乘积代价有只依赖 $H$ 的上界。对所有 $j$ 求和时，$\sum_{j\ge0}e^{-j}$ 收敛。见 [LogBudget.uniform](GoldbachLogBudget.lean)、[EulerCover.bound](GoldbachEulerCover.lean)、[PrimeTilt.witness](GoldbachTilt.lean) 和 [RowMoment.moment](GoldbachRowMoment.lean)。

**从平方自由约数推进到所有约数。** 写 $x=d^2u$，其中 $u$ 平方自由，允许 $d,u$ 有公因子。此时

$$
\tau(x)^s\le\tau(d)^{2s}\exp\big(s\log 2\cdot\omega(u)\big).
$$

先处理 $d^2\le Y$ 的情形。对商 $u$ 使用前一步，原变量的模数为 $d^2m\le Y^2\le X$。由 $\varphi(d^2m)\ge\varphi(d^2)\varphi(m)$，每个 $d$ 额外付出的系数不超过 $\tau(d)^k/\varphi(d^2)$，其中整数 $k\ge 2s$。这些系数之和收敛。实际只需取 $d\le\lfloor L^{4+a}\rfloor$，超过此限的平方因子用整数总数估计和高阶约数矩处理。见 [SquareRows.row](GoldbachSquareRows.lean)、[SquarePrice.series](GoldbachSquarePrice.lean)、[TauPowers.main](GoldbachTauPowers.lean) 和 [TauError.remove](GoldbachTauError.lean)。

以上从已验证的筛法同余类上界出发。这里没有对文献优先权作判断。关于 U4 的题意和早期归约也可参看[原项目讨论 #9216](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9216)。

## 4. 如何复核

本包只需 Lean 4.36.0 和 Mathlib 版本 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本次从 12 个已有研究模块和 20 个新增模块编译，共检查 667 条定理声明，其中新增 85 条，包含辅助引理。第十三版其他模块不在本次依赖链中。最终入口为 [GoldbachRemaining.lean](GoldbachRemaining.lean)。

在本目录可用 Python 3.11 或更新版本回放有限检查并核对文件。

~~~bash
sha256sum -c moments-SHA256SUMS
python3 -B audit_moments.py
~~~

在已有相应 Mathlib 依赖的 Lean 项目根目录运行以下命令。可使用[原项目的固定工具链](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08448dac710a863aaefa784b2b31b7838b6d70f4/lean)。脚本读取当前目录的 Lake 清单，核对 Mathlib 版本。把脚本路径换成实际解压位置。

~~~bash
python3 -B /path/to/Goldbach-Moments/verify_moments.py --kernel
~~~

默认在新的临时目录从源码编译，只导入 Mathlib 和本包中的研究模块。若已设置好 Lean 路径和 LEAN_PATH，可加 `--use-lean-path`。`--kernel` 会对全部新模块额外执行 leanchecker。本次内核回放独立于脚本的第二次重编译。公理输出中只出现 `propext`、`Classical.choice` 和 `Quot.sound`。这不会消去定理陈述中列出的假设。可查阅[逐条公理清单](moments-axioms.txt)、[重编译输出](moments-verification.txt)、[内核回放](moments-kernel.txt)和[有限检查结果](moments-checks.json)。

有限检查包括 12,886 组前段选取、1,152 组有理权重、20,000 个整数的平方分解和 3,500 组同余计数。对 $N=128$ 的合格替换，还遍历两侧并集的 1,023 个非空子集，用高精度小数比较最优权重与三个备选值。该算例用三角不等式验证 $C=0$ 时的特征误差。这些算例用于查错，渐近结论由 Lean 证明。

2026 年 12 月 31 日以官方命令行核对题目，状态为开放，题面 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。脚本对照 [SemiprimeReduction.Published](GoldbachCertificates.lean) 核实这一摘要。本包未包含官网私密题解。这里报告的检查在本地执行，无整题提交或官网通过记录。
