# U4 容量上界中，哪些被删素数可以放回？

**结论**　对每个被删素数 $d$，如果补数 $N-d$ 是素数或属于新增集，就能得到 U4 要求的上界。这个条件涵盖 [PR #9652](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9652) 提出的修订版。修订版的完整题面已在本地用 Lean 检查。现行 U4 允许另一类删除，它们的统一上界仍待证明。

**Summary.** The capacity bound holds when every deleted prime has a complement that is prime or belongs to the added set. This covers the proposed revision in #9652. For the current U4 statement, the open part is a uniform estimate on a subset of the deletions that can be restored without creating a pair. All Lean checks reported here are local.

**第十三版新增**　[两侧部分覆盖](#各覆盖一半离容量上界还有多远)给出无条件上界和受限问题的分界。两张合法素数表的长度之积至多为 $\log N$、至多共用三项时，两侧各覆盖 $1/2+b/\log\log N$ 就够了，$b>0$ 固定。[每对只删一个端点](#每对只删一个端点表示数能推到哪里)给出有条件的表示数下界。见式 (28) 至 (35)。现行 U4 与强哥德巴赫猜想均未解决。

## 两个版本的差别

当前任务为 `L-sieve-parity-u4-beurling-capacity-obstruction`。下文用 $N$ 表示题面的 $H$，用 $C$ 表示 $C_0$。

| 题面 | 对每个被删素数 $d$ 的要求 | 本地进展 |
| --- | --- | --- |
| [现行 U4](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5261cf0de1b6b42007762dfa578fb3989ce95ce6/research/problems/sieve-parity/routes/04-type1-clearance-and-capacity/tasks/L-sieve-parity-u4-beurling-capacity-obstruction.json) | $d<N$ | 有部分上界和等价归约，整题未解 |
| [#9652 中的 v2 提案](https://github.com/olxxo/goldbach-proofs/blob/db192b9336df32ded3849438aea47edae885d372/research/problems/sieve-parity/routes/04-type1-clearance-and-capacity/tasks/L-sieve-parity-u4-beurling-capacity-obstruction-v2.json) | $d<N$ 且 $N-d$ 为素数 | `U4PrimeComplement.verified` 检查通过 |

两段 Lean 题面的唯一差别是新增的 `(H - p).Prime` 条件。提案背景可参看[原验证脚本 §4B](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca/verification/pkg3_typeI_and_obstructions/verify_w20_u4_capacity.py#L349-L358)。截至本次核对，Goldbach.tech 目录中只有第一行的题目。

固定 $C\ge 0$。对充分大的偶数 $N$，从小于 $N$ 的素数集合中删去 $D$，添入同样多的合数 $A\subseteq [2,N)$。所得集合中没有两个数之和为 $N$，包括两个数相等的情形。令 $L=\log N$。若对每个 $1\le q\le\sqrt N$ 和每个模 $q$ 的狄利克雷特征 $\chi$ 都有

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le \sqrt N\,L^C,
$$

就称 $(D,A)$ 为合格替换。两个版本的目标都是对各自条件下的所有合格替换证明

$$
|D|\ll_C F(N),\qquad F(N)=\frac{N(\log L)^2}{L^3}.
$$

## 现行 U4 的分界

记 $D_0$ 为所有满足以下两项的 $d\in D$ 构成的集合。

- $N-d$ 不是素数。
- $N-d\notin A$。

把 $D_0$ 的元素同时放回也不会产生和为 $N$ 的数对。称这些删除为**可恢复删除**。放回后等基数条件和特征和检验可能失效，因此以下估计始终使用原来的 $(D,A)$。

在现行题设下，`ExplicitCertificates.active_estimate` 给出

$$
|D\setminus D_0|\ll_C F(N).
$$

当 $D_0=\varnothing$ 时，`ExplicitCertificates.no_free_estimate` 给出完整的容量上界。一般情况下，`ExplicitCertificates.exact_free` 将现行 U4 等价地归约为 $|D_0|\ll_C F(N)$。

例如 $N=128$ 时，取 $D=\lbrace 5,19,23,31,61\rbrace$ 和 $A=\lbrace 9,33,35,51,63\rbrace$。这是一组合格替换，特征和误差至多为 $10<\sqrt{128}$。其中 $D_0=\lbrace 5,23\rbrace$，相应补数是 $123=3\cdot41$ 与 $105=3\cdot5\cdot7$。这个例子展示两版假设的差别，不能反驳渐近上界。

## 可恢复删除中已控制的部分

取 $z=\lfloor\exp(L/512)\rfloor^{16}$，称不超过 $z$ 的素数为小素数。对任意小素数集 $B$，令 $U_B$ 包含 $D$ 中满足下列任一条件的 $d$。

1. $N-d\le z^2$。
2. $N-d$ 没有小素因子。
3. $N-d$ 恰有一种小素因子，且它在 $B$ 中，重数不限。

当 $B$ 包含全部小素数时记为 $U$。它覆盖所有补数为两个素数之积的删除，允许两个素数相同。定义

$$
P_N=\prod_{p\mid N,\ p\ {\rm prime}}\frac{p}{p-1},
\qquad c(B)=1+\sum_{p\in B}\frac{6}{p}.
$$

- **逐点界**　$|U|\ll_C P_N F(N)$。对 $K\ge 1$，若 $c(B)\le K$，则 $|U_B|\ll_C K F(N)$。
- **平均界**　取任意 $S\subseteq[1,Y]$，其中每个元素都是充分大的偶数。为每个 $N\in S$ 任取一组合格替换，记对应的 $U$ 为 $U_N$。有 $\sum_{N\in S}|U_N|/F(N)\ll_C Y$。右侧依赖区间长度 $Y$，稀疏集合上不能直接换成 $|S|$。
- **排除一部分目标**　对每个固定的 $C$ 和所有充分大的正整数 $X$，在 $[1,2X]$ 内至少有 $X/10^7$ 个偶数根本不存在合格替换。

对应声明为 `LocalCapacity.pointwise`、`LocalCapacity.sharp_selection`、`LocalCapacity.mean_capacity` 和 `ManyTargets.positive_proportion`。$P_N$ 随 $N$ 变化，平均界仍不足以给出所有偶数上的统一常数。

## 精确剩余问题

在 $A$ 中取出形如 $uv$ 的元素组成 $A_{*}$，其中 $u,v$ 为素数且

$$
\sqrt N/L^{C+264}<u\le v<\sqrt N L^{C+264}.
$$

令 $D_m,A_m^{*}$ 分别为 $D,A_{*}$ 中与 $N$ 模 $m$ 同余的元素个数。对每个 $d\in D$，考虑所有满足 $m\mid N-d$ 且 $1\le m\le\sqrt N/L^{C+4}$ 的整数 $m$。若存在这样的 $m$ 使以下两式中至少一式失效，就把 $d$ 计入例外集 $I$。

$$
A_m^{*}\ge\frac{N}{mL^4},\qquad |D_m-A_m^{*}|\le D_m/L.
$$

`ReflectedCounts.discard` 给出 $|I|\le 6N/L^3$。因此同一集合 $D\setminus I$ 中的每个元素都同时满足所有相关除数的限制。不同除数对应的新增元素可能重叠。

给定 $K\ge 1$，定义

$$
R_{K,B}=(D_0\setminus I)\setminus
\begin{cases}
U & P_N\le K,\\
U_B & P_N>K.
\end{cases}
$$

**尚待证明的命题**　对每个 $C\ge 0$，存在 $K\ge 1$ 和 $M>0$，使得对所有充分大的偶数 $N$ 及其每一组合格替换，都能选取小素数集 $B$，满足 $c(B)\le K$ 且 $|R_{K,B}|\le M F(N)$。其中 $B$ 可以依赖 $N,D,A$，而 $K,M$ 和起点只依赖 $C$。

`FreeReduction.exact_remaining` 验证的是这个命题与现行 U4 等价。剩余补数都大于 $z^2$。它们要么含有两种不同的小素因子，要么恰有一种小素因子 $p$，且 $P_N>K$、$p\notin B$。以下进一步限制这两类补数。

## 补数在中间区间的素因子

现在可以进一步缩小 $R_{K,B}$。令 $\ell=\log L$，取任意固定整数 $k\ge1$，对每个 $d\in D$ 记

$$
J_k(d)=\lbrace p\text{ 为素数}\mid L^k<p\le z,\ p\nmid N,\ p\mid N-d\rbrace .
$$

**没有这类素因子时，上界已达标。** `LogWindow.gap_bound` 给出

$$
\left|\lbrace d\in D\mid J_k(d)=\varnothing\rbrace\right|\ll_C (1+k)F(N).
$$

这允许补数中出现任意多种不超过 $L^k$ 的素因子。更一般地，若 $T$ 为包含 $N$ 全部素因子的有限素数集，`MaskCapacity.capacity` 给出

$$
\left|\lbrace d\in D\mid
   \forall p\le z\text{ 为素数},\ p\mid N-d\Rightarrow p\in T\rbrace\right|
\ll_C \frac{N\ell}{L^3}\prod_{p\in T}\frac{p}{p-1}.
$$

$T$ 可以依赖整组替换。固定 $0<t<1$，`WindowTail.lower_tail` 和 `WindowTail.relative` 给出

$$
\left|\lbrace d\in D\mid |J_k(d)|\le t\ell\rbrace\right|
\ll_{C,k} F(N)L^{t-t\log t}
=o_{C,k,t}\left(\frac{N\ell}{L^2}\right).
$$

取 $t=1/2$，右侧上界中的 $L$ 指数为 $-3+(1+\log 2)/2\approx -2.1534$。它仍比目标上界多一个随 $N$ 增长的因子。

### 进一步的等价归约

记 $\tau(m)$ 为正约数个数，令 $H=6\ell |D|+3N/L^3$。沿用前述 $D_p$ 和 $A_p^{*}$ 的计数。定义

$$
R'_{K,B,k}=\lbrace d\in R_{K,B}\mid
  \tau(N-d)\le L^4,\quad \exists p\in J_k(d),\ pD_p\le H\rbrace .
$$

`WindowReduction.exact_window` 验证，对每个固定 $k\ge1$，把前述尚待证明的命题中的 $R_{K,B}$ 换为 $R'_{K,B,k}$，仍与现行 U4 等价。这个更小的集合依然需要统一上界。

`WindowSpread.dichotomy` 给出大规模替换必须满足的计数条件。对每个固定的 $C,k$，存在常数 $c_{C,k}>0$。若充分大的偶数 $N$ 有一组合格替换满足 $|D|>c_{C,k}F(N)$，则 $R'_{1,\varnothing,k}$ 包含超过一半的删除。把所有 $d\in R'_{1,\varnothing,k}$ 对应的、满足 $p\in J_k(d)$ 且 $pD_p\le H$ 的素数汇总去重，得到超过 $L^k/(18\ell)$ 个。它们都满足前述对 $A_p^{*}$ 和 $D_p$ 的同余计数限制。这里计数的是整组替换中的不同素数，单个补数无需含有这么多素因子。

## 同时保留同余和补数的小素因子

此前的 $D_m,A_m^{*}$ 逐个模数计数，允许同一个新增数反复出现。现在可以为每个模数选一份从 $D$ 到 $A$ 的双射，并让各轮中符合下述条件的指定配对互不重复。

令

$$
X=\lfloor N^{1/16}\rfloor,\quad
y=\left\lfloor\exp\!\left(\frac{L}{576\ell}\right)\right\rfloor,\quad
E_0=N/L^5.
$$

对 $x>0$，记 $s_y(x)$ 为 $x$ 的所有不超过 $y$ 的素因子按重数相乘的结果，空积为 1。对每个 $1\le q\le X$，用下面的有序对给 $n<N$ 分类。

$$
\lambda_q(n)=\big(n\bmod q,\ s_y(N-n)\big).
$$

在 $A$ 中取出半素数集合 $A^\circ$，要求两素因子满足 $\sqrt N/L^{C+5}<u\le v<\sqrt N L^{C+5}$，允许 $u=v$。这比前文定义 $A_{*}$ 时用的区间窄。令 $b_D(r,m)$ 和 $b_A(r,m)$ 分别为 $D$ 和 $A^\circ$ 中标签为 $(r,m)$ 的个数，省略对 $q$ 的依赖。

**单个模数。** `ProfileVariation.variation` 和 `ProfileMatching.matching` 分别给出

$$
\sum_{r=0}^{q-1}\sum_{m=1}^N |b_D(r,m)-b_A(r,m)|\le 268E_0
$$

以及一份双射 $f_q:D\to A$。除至多 $268E_0$ 个 $d$ 外，$a=f_q(d)$ 属于 $A^\circ$ 且 $\lambda_q(d)=\lambda_q(a)$。这同时保证 $d\equiv a\pmod q$，且对所有素因子都不超过 $y$ 的正整数 $t$，有 $t\mid N-d$ 当且仅当 $t\mid N-a$。这包括所有相关素数幂。两个补数也可能都没有这样的素因子。

**全部模数。** `ProfileRows.all_moduli` 给出一族双射 $f_q:D\to A$ 和指定子集 $V_q\subseteq D$，每个 $1\le q\le X$ 都满足 $|D\setminus V_q|\le670N/L^4$。对每个 $d\in V_q$，仍有 $f_q(d)\in A^\circ$，两者标签相同。该标签 $(r,m)$ 还满足

$$
m\le X,\qquad
\min\{b_D(r,m),b_A(r,m)\}\ge \frac{N}{qmL^5},\qquad
|b_D(r,m)-b_A(r,m)|\le b_D(r,m)/L.
$$

若 $q\ne q'$ 且 $d\in V_q\cap V_{q'}$，则 $f_q(d)\ne f_{q'}(d)$。只对指定子集要求不重复。令 $T$ 为至少在 $(1-1/L)X$ 个模数下属于 $V_q$ 的删除。`ProfileRows.row_bound` 给出 $|D\setminus T|\le670N/L^3$。

### 大规模替换需要怎样的二分图？

对上述一族双射，仅在 $d\in V_q$ 时连接 $d$ 和 $f_q(d)$，用 $q$ 标记这条边。每个顶点上所有边的标记互不相同，每对顶点至多连一条边。

`ProfileReduction.dichotomy` 给出以下必要条件。固定 $C\ge0$ 和正整数 $k$。存在 $B_{C,k}>0$，使得当充分大的偶数 $N$ 有一组合格替换满足 $|D|>B_{C,k}F(N)$ 时，可以选取上述一族双射以及两侧的子集

$$
U'\subseteq R'_{1,\varnothing,k}\cap T,\qquad W'\subseteq A^\circ,\qquad
\min\{|U'|,|W'|\}\ge |D|/4.
$$

只保留这两个子集之间的边，每个顶点仍至少有 $X/4$ 个不同的邻点。

`ProfileReduction.exact_graph` 验证，对任意固定的 $k\ge1$，现行 U4 等价于以下尚未证明的估计。对每个固定 $C\ge0$，所有充分大的偶数、所有合格替换、所有满足上述整族条件的双射和指定子集，以及所有满足上述包含关系、规模下界和度数下界的 $U',W'$，都有 $|U'|\ll_{C,k} F(N)$。目前的下界只限制大规模替换必须具有的结构，仍未得到这个上界。

## 两侧补数的除数能否集中在少数区间？

仍取上面的 $X,y,z$。和 $s_y$ 一样，$s_z(x)$ 也按重数计入所有不超过 $z$ 的素因子。下面两个估计都适用于整组 $D\cup A$，区间位置可以在看过替换后选取。

**较高截断点 $z$。** 取实数 $b\ge0$ 和正整数 $H$。定义 $Z_b(H)$ 为所有满足下列条件的 $n\in D\cup A$ 构成的集合。存在正整数 $m,u$ 使

$$
N-n=mu,\qquad H\le m\le \min\{HL^b,X\},\qquad
p\nmid u\ \text{对每个素数 }p\le z.
$$

允许 $u=1$。若有多个 $m$ 可选，每个 $n$ 只计一次。`SliceWindow.estimate` 给出一致上界

$$
|Z_b(H)|\ll_C (1+b)F(N).
$$

特别地，若 $s_z(N-n)$ 本身落在上述区间，就可以取它为 $m$。还允许 $m$ 含有大于 $z$ 的素因子，所以即使 $s_z(N-n)<H$，也可能计入 $Z_b(H)$。这里对小素因子的种数和重数都没有单独的限制。

**较低截断点 $y$。** 对每个满足 $H\ge L$ 的整数 $H$，定义

$$
Y(H)=\{n\in D\cup A\mid H\le s_y(N-n)\le 2H\}.
$$

`ClassInterval.deleted` 和 `ClassInterval.added` 给出 $|Y(H)|\ll_C F(N)$。这里没有 $X$ 的上限，但要求区间起点至少为 $L$。

因此，若固定数量的上述区间合起来覆盖至少固定正比例的删除或新增元素，并且 $b$ 有固定上界，就能对这类替换得到目标量级。此时隐常数还依赖于区间数、覆盖比例和 $b$ 的上界。一般情形还可能分散在越来越多的区间中，或有 $s_z(N-n)>X$ 的补数。

### 先固定配对，再选取区间

固定 $C\ge0$、整数 $k\ge1$、整数 $r\ge0$ 和实数 $b\ge0$。允许任选两组正整数起点 $I_Z,I_Y$，各至多 $r$ 个，且 $I_Y$ 中的每个起点至少为 $L$。从图的两侧删去

$$
Z_b(1)\ \cup\ \bigcup_{H\in I_Z}Z_b(H)\ \cup\ \bigcup_{H\in I_Y}Y(H).
$$

`SliceReduction.dichotomy` 给出常数 $B_{C,k,r,b}>0$。若充分大的偶数 $N$ 有合格替换满足 $|D|>B_{C,k,r,b}F(N)$，则可以**先固定**上节整族双射和指定子集。随后无论怎样选取这两组起点，剩余顶点中总能找到满足上节条件的 $U',W'$。两侧仍各有至少 $|D|/4$ 个顶点，最小度仍至少为 $X/4$。这两个子集允许随起点改变。

**还差的上界。** `SliceReduction.exact_intervals` 验证，对每组固定的 $k,r,b$，现行 U4 等价于以下未决命题。对每个 $C\ge0$、所有充分大的偶数和所有合格替换，给定任意满足上节条件的整族配对，总能选择两组允许的起点，使删点后**所有**满足上节条件的 $U',W'$ 都有 $|U'|\ll_{C,k,r,b}F(N)$。目前尚未证明这样的起点总能选到。

## 表示数很少时，素数特征和必须有多大？

记 $R(N)$ 为 $p+q=N$ 的有序素数对数，$p=q$ 时计一次。给定非负整数 $d$，用 $\mathcal C_d(N)$ 表示下面的**额外估计**。对所有实数 $x\ge 1$ 满足 $32x\le N$，所有整数 $1\le q\le N$ 和模 $q$ 的非主狄利克雷特征 $\chi$，都有

$$
\left|\sum_{x<p\le 32x,\ p\ \mathrm{prime}}\chi(p)\right|\le \sqrt{x}\,L^d.
$$

这个估计只涉及普通素数，模数上限是 $N$。原题检验的是两个替换集的差，模数上限是 $\sqrt N$。两项条件必须区分。

**无条件的二择一结论。** `PrimeInverse.test_or_swap` 给出，对任意固定的非负整数 $d$ 和实数 $B>0$，当 $N$ 充分大且

$$
R(N)\le \sqrt N\,L^{2d+15}
$$

时，以下两件事至少发生一件。

1. 至少有一个区间和一个非主特征违反 $\mathcal C_d(N)$ 的估计。
2. 存在满足现行题面全部替换条件的 $D,A$，检验指数为 $C=2d+16$，且 $|D|>B F(N)$。

这里 $B$ 在 $N$ 之前确定，检验指数与 $B$ 无关。若有某个固定的 $d$，使无穷多个偶数同时满足上述表示数上界和 $\mathcal C_d(N)$，则现行 U4 为假。`PrimeInverse.refutation_criterion` 给出了这一推论，尚未证明存在这样的无穷序列。

**条件推论。** 若现行 U4 成立，则每个充分大的、满足上述表示数上界的偶数必有第一种情况。再假设存在一个固定的 $d$，使 $\mathcal C_d(N)$ 对所有充分大的 $N$ 成立，则对任意固定非负整数 $j$，所有充分大的偶数都满足

$$
R(N)>\sqrt N\,L^j.
$$

`PrimeInverse.abundance` 和 `PrimeInverse.asymptotic_goldbach` 均保留这两个假设。这里没有证明任何一个假设，也没有给出可以衔接有限验证的起点。

## 一个可以用整数核对的等价条件

设 $P$ 为小于 $N$ 的素数集，$E=\sqrt N L^C$。取常数函数 1 及所有原题模数范围内的特征，收集它们的实部、虚部及各自的负值，去掉重复函数，得到一组实函数 $f_j$。另设一项 $f_\star(n)$，在素数上取 0，在其他整数上取 $-1$。给定 $M>0$，定义

$$
T_\star=-M F(N),\qquad T_j=2E+\sum_{p\in P} f_j(p)\quad(j\ne\star).
$$

对实函数 $v$，记

$$
K_N(v)=\sum_{1\le i<N/2}\max\bigl(0,\ \mathbf 1_{i>1}v(i),\ v(N-i)\bigr).
$$

这保留 $N-1$，排除 1 和偶数的中点。`GlobalExact.exact_global` 证明现行 U4 等价于如下命题。对每个 $C\ge0$，存在 $M>0$，使每个充分大的偶数 $N$ 都有非负且不全为零的实系数 $w_j$ 满足

$$
\sum_j w_jT_j+K_N\!\left(-\sum_j w_j f_j\right)\le0.
$$

求和包括 $\star$。这里的系数可依赖于 $N$，同一组系数要同时处理全部补数对。常数 $M$ 和起点允许随 $C$ 改变。

**有限的整数检验。** 再任意固定非负整数 $k$，令 $m=\lceil N/L^{2k}\rceil$。取整数表 $a_j,b_{jn}$ 满足

$$
NT_j\le a_j\le NT_j+2,\qquad
-Nf_j(n)\le b_{jn}\le -Nf_j(n)+2\quad(2\le n<N).
$$

`SparseExact.exact_sparse` 证明，现行 U4 也等价于以下命题。对每个 $C\ge0$ 存在 $M>0$，使每个充分大的偶数、每份符合上述范围的整数表，都能找到非负整数 $u_j$ 满足

$$
\sum_j u_j=m,\qquad
\sum_j u_j a_j+K_N\!\left(n\mapsto\sum_j u_j b_{jn}\right)\le0.
$$

常数和起点也可依赖于固定的 $k$。给定表和 $m$ 后，每个 $u_j$ 只需在 0 到 $m$ 之间取值，得分完全用整数计算。`SparseExact.certified` 另给出逐点结论。对于任意 $N\ge4$，将 $T_\star$ 改为 $-H$ 后，只要有一份合规表及一组通过检验的次数，就有 $|D|\le H$。

例如 $N=35\,928\,036$、$C=k=0$ 时，一份整数算例给出 $H=2\,004\,755$，小于 $|P|=2\,200\,111$。这是独立程序复算的单点结果。**仍须证明的是对所有充分大偶数的统一存在性。** 有限搜索无法替代这一步。

## 只给素数对赋整数权重

以下用 $\mathcal R_N=\{p:p<N-p,\ p,N-p\ \text{均为素数}\}$ 表示无序素数对，以较小的一端为编号。它与前文的有序计数 $R(N)$ 不同。中点 $N/2$ 不计入 $\mathcal R_N$。令 $\ell=\log L$，$E_j=\sqrt N L^j$。

先放宽求和条件。取 $S\subseteq[2,N)$，使 $|S|=|P|$，并要求 $D=P\setminus S$、$A=S\setminus P$ 通过原题指数 $C$ 的全部特征和检验。此时允许 $S$ 内有任意和为 $N$ 的数对。`LooseSieve.paired_estimate` 给出无条件上界

$$
\#\{p\in P\setminus S:N-p\ \text{为素数}\}\le B_C F(N).
$$

该式对所有充分大的偶数成立，$B_C$ 与 $S,N$ 无关。它还会计入被删的素数中点。

记 $Z(S)$ 为两端都不在 $S$ 的无序素数对，$T(S)$ 为两端都在 $S$ 的无序素数对。固定非负整数 $j$，每对取一个非负整数 $w_p$，要求 $w_p E_j\le N$。考虑同一组权重对所有指定的 $S$ 同时满足

$$
|S\setminus P|+\sum_{p\in Z(S)}w_p
\le H+\sum_{p\in T(S)}w_p. \tag{1}
$$

**素数对较多时有显式解。** 对任意 $U\subseteq\mathcal R_N$ 满足 $|U|\ge (3B_C+1)F(N)$，在 $U$ 上取 $w_p=\lceil N/F(N)\rceil$，其余取零。`RateUniform.many` 证明，对所有充分大的偶数，式 (1) 取 $H=0$ 即成立，无须排除任何和为 $N$ 的数对。特别地，这一范围内不可能存在原题的合格替换，因为它必须拆开或删掉每一对。

**剩余问题与原题等价。** 现在只允许 $S$ 内和为 $N$ 的数对两端都是素数，允许素数中点。`RateExact.exact_sparse_pairs` 证明，对每个固定的 $j$，现行 U4 等价于下列命题。

> 对任意 $C\ge0$、$K>0$，存在 $M>0$，使每个充分大的、满足 $|\mathcal R_N|< K F(N)$ 的偶数 $N$，都能选出一组上述权重，使式 (1) 取 $H=M F(N)$ 时对所有这样的 $S$ 成立。

对原题的合格替换，右侧的 $T(S)$ 为空，故式 (1) 给出所需上界。反方向要让一组整数同时约束许多仍保留素数对的集合。这个方向也已形式化。**在素数对较少的范围内，这组权重的统一存在性仍待证明。**

## 多组合格替换必须拆开哪些共同的素数对？

称一组替换拆开了某对，是指它恰好删除该对的一端。固定非负整数 $d,j,k$，以及实数 $B>0$。`LoadCommon.alternative` 给出无条件结论。每个充分大的 $N$ 至少满足以下一项。

1. 上文的素数特征和估计 $\mathcal C_d(N)$ 失效。
2. 任取 $k$ 组检验指数为 $j$ 的合格替换，都有超过 $E_j$ 对无序素数对被这 $k$ 组替换共同拆开。对同一对，各组删除的端点可以不同。
3. 存在一组合格替换，其检验指数为 $\max(2d+16,j+1)+11$，且 $|D|>B F(N)$。

因此，若假设现行 U4，则每个充分大且满足 $\mathcal C_d(N)$ 的偶数都满足第 2 项。这里的 $k$ 在 $N$ 之前固定。该结论不保证合格替换存在。

## 超过平方根后，多少个不同的导子会检验超标？

令 $Q_*(N)=\sqrt N\exp(2\ell^2)$。对任何固定的 $\varepsilon>0$，当 $N$ 充分大时都有 $Q_*(N)\le N^{1/2+\varepsilon}$。对给定的 $(D,A)$，称 $q$ 为异常导子，若 $\sqrt N<q\le Q_*(N)$，且有模 $q$ 的本原非主特征 $\chi$ 满足

$$
\left|\sum_{a\in A}\chi(a)-\sum_{p\in D}\chi(p)\right|>E_j .
$$

同一导子上多个特征超标只计一次。以上模数都超出原题的检验范围。

**无条件的三种可能。** 固定非负整数 $d,j,k$ 和实数 $B>0$。`EdgeCount.alternative` 证明，每个充分大的 $N$ 至少满足以下一项。

1. $\mathcal C_d(N)$ 失效。
2. 存在检验指数为 $2(d+j)+28$ 的合格替换，且 $|D|>B F(N)$。
3. 对每个 $0\le C\le j$ 和每组检验指数为 $C$ 的合格替换，异常导子的个数严格大于 $k$。

`EdgeObstruction.alternative` 还给出更强的排除性质。在前两项都不成立时，对检验指数为 $j$ 的每一组合格替换，任给 $1\le m\le N^k$，都有一个异常导子 $q$ 含素因子 $p$，满足

$$
(k+1)L<p\le32(k+1)L,\qquad p\nmid N,\qquad p\nmid m.
$$

若异常导子至多有 $k$ 个，把它们的乘积取作 $m$ 就得到矛盾。空积取 1。

**条件推论。** 若现行 U4 成立，则每个充分大且满足 $\mathcal C_d(N)$ 的偶数都满足第 3 项。选取 $B$ 时使用 U4 在固定指数 $2(d+j)+28$ 下给出的常数。`EdgeCount.uniform` 进一步假设某个固定 $d$ 对所有充分大的 $N$ 都有 $\mathcal C_d(N)$，才可对所有充分大偶数得出这个结论。这里保留两个假设，也没有排除这些异常导子实际出现的可能。

## 多个不合格的集合能否拼出一组合格替换？

**可以，关键在于先平均，再统计冲突。** 仍记 $E_c=\sqrt N L^c$。这一节 $c$ 为非负整数。取任意有限族 $S_x\subseteq[2,N)$ 及非负实数 $u_x$，使 $\sum_x u_x=1$。用 $z(n)=\sum_{x:n\in S_x}u_x$ 表示平均占用率，区间外取 0。定义

$$
G=\sum_x u_x|S_x\setminus P|,\qquad
W=\sum_{1\le i<N/2}\max\{0,z(i)+z(N-i)-1\}.
$$

中点不计入 $W$。用 $\mathcal F_N$ 表示以下实函数组成的集合。它包含常数 $0,1,-1$，以及模数 $1\le q\le\sqrt N$ 的狄利克雷特征的实部、虚部及各自的负值。对实函数 $f$ 记

$$
\Delta(f)=\sum_{2\le n<N}z(n)f(n)-\sum_{p\in P}f(p).
$$

只要求 $W\le E_c$，且每个 $f\in\mathcal F_N$ 都满足 $\Delta(f)\le E_c$。**单个集合没有等基数、无冲突或特征和限制。**

`MixExact.make` 给出，当 $N\ge4$、$L\ge64$ 且 $2|P|+3<N$ 时，可得到一组满足原题全部替换条件的 $D,A$，检验指数为 $c+3$，且

$$
|D|\ge G-E_{c+2}.
$$

所得集合记为 $T=(P\setminus D)\cup A$。对所有模数不超过 $N$ 的特征的实部、虚部及其负值，还同时有 $\sum_{n\in T}f(n)-\sum_{p\in P}f(p)\le\Delta(f)+E_{c+2}$。

`MixExact.exact_average` 证明，现行 U4 等价于对每个固定 $c$，以上所有混合在充分大偶数上都满足 $G\ll_c F(N)$。这一步没有用到 $\mathcal C_d(N)$。

### 一个能逐项核对的重排

在 $N=128$ 时，将两组输入分别取为 $X=P\cup A_1\cup A_2$、$Y=P\setminus(D_1\cup D_2)$，各占一半。下表给出输出 $T_i=(P\setminus D_i)\cup A_i$。

| $i$ | $D_i$ | $A_i$ |
| --- | --- | --- |
| 1 | $19,31,61,103,107,113$ | $9,15,21,25,33,35$ |
| 2 | $67,83,89,97,101,109$ | $4,27,39,45,51,63$ |

输入大小为 43 和 19，分别比 $|P|$ 多 12 个和少 12 个，均未通过 $C=0$ 的模 1 检验。$X$ 中有 9 对数相加等于 128。两个输出各有 31 个元素，都通过原题 $C=0$ 的检验。对任意函数 $f$，两个输入上求和的总和与两个输出上求和的总和相同。`MixExample.reallocate` 和 `MixExample.both` 分别核验这个恒等式和两组合格替换。这个小例子经过单独验证，不依赖上述渐近条件。

## 素数对少时，整数权重的范围与失败判据

记 $R=|\mathcal R_N|$。给定 $H$，这次只考察同时满足以下条件的单个集合 $S\subseteq[2,N)$。

- $S$ 内和为 $N$ 的数对只能是素数对，允许素数中点。
- 对每个 $f\in\mathcal F_N$，有 $\sum_{n\in S}f(n)-\sum_{p\in P}f(p)\le E_c$。
- $|S\setminus P|>H$。

记这一族集合为 $\mathcal B$。对第 $i$ 对无序素数，若两端都在 $S$ 中，令 $b_i(S)=1$。两端都不在时取 $-1$。恰好有一端时取 0。

**新的整数判据。** `MixRates.exact_cap` 证明，现行 U4 等价于下述命题。对每个固定 $c$，存在 $M>0$，使每个充分大的偶数在 $H=M F(N)$ 时，都有同一组非负整数权重满足

$$
w_i\le\left\lceil\frac{2R+1}{E_c}\right\rceil,\qquad
\sum_{i\in\mathcal R_N}w_i b_i(S)\ge R+1
\quad\text{对每个 }S\in\mathcal B. \tag{2}
$$

式 (2) 允许集合大小偏离 $|P|$，只检查超过门槛的集合，并要求统一的下界 $R+1$。前文式 (1) 使用等基数集合，约束随集合而变。若 $R=0$，式 (2) 要求 $\mathcal B$ 为空。

**失败时能找到多短的集合清单？** 令

$$
s=\max\left\{1,\left\lceil(R/E_c)^2\right\rceil\right\}.
$$

若 $E_c>0$ 且找不到式 (2) 的权重，`PackFinite.failed` 给出 $s$ 个属于 $\mathcal B$ 的集合 $S_1,\ldots,S_s$，允许重复，满足

$$
\sum_{i\in\mathcal R_N}\max\left\{0,\sum_{a=1}^s b_i(S_a)\right\}<2sE_c. \tag{3}
$$

在 $N\ge4$、$L\ge64$、$2|P|+3<N$ 的条件下，**只要**找到式 (3) 的清单，就可得到一组原题检验指数为 $c+4$、规模 $|D|>H-E_{c+3}$ 的合格替换。`PackBridge.recover` 核验了这一步。若 $R\le E_c$，则 $s=1$，每个 $S\in\mathcal B$ 单独就满足式 (3)。

`PackBridge.exact_packets` 给出又一个等价问题。对每个固定的 $c$，能否找到 $M>0$，使每个充分大的偶数在 $H=M F(N)$ 时都没有式 (3) 的清单？**这个统一排除结论仍然开放。** 在固定的 $N,H$ 上，式 (2) 和式 (3) 没有被断言为互斥。

## 同一份清单能否同时检出所有替换？

接下来讨论的是平方根以上的特征检验清单。它与式 (3) 的集合清单是两个不同的对象。

固定非负整数 $d,j,r,k$ 和实数 $B>0$，令 $c=j+r+10$，$b=\lceil N/L^{2r}\rceil$。`JointSwap.alternative` 证明，每个充分大的 $N$ 至少满足以下一项。

1. 普通素数的特征和估计 $\mathcal C_d(N)$ 失效。
2. 存在检验指数为 $2(d+j+r)+54$ 的合格替换，且 $|D|>B F(N)$。
3. 若指数 $c$ 下存在合格替换，则任给整数 $1\le m\le N^k$，都能选一份长度 $b$、允许重复的清单 $f_1,\ldots,f_b$，同时满足下列要求。

每项都是一个本原非主特征的实部或虚部，允许乘上 $-1$。其导子 $q$ 满足 $\sqrt N<q\le Q_*(N)$，且含有素因子 $(k+1)L<p\le32(k+1)L$，其中 $p\nmid Nm$。清单可以依赖 $m$，在选取 $(D,A)$ 之前确定。对任意 $0\le C\le c$ 和任意检验指数为 $C$ 的合格替换，记

$$
h_a=\sum_{n\in A}f_a(n)-\sum_{n\in D}f_a(n).
$$

同一份清单满足

$$
\sum_{a=1}^b h_a>bE_c,\qquad
4|D|\cdot\#\{a:h_a>E_c/2\}>bE_c.
$$

最后一个下界按清单位置计数，重复项也要计入。这里控制的是**带符号的和**，不同替换可以在不同位置超标。

若现行 U4 成立，对充分大且满足 $\mathcal C_d(N)$ 的偶数就能推出第 3 项。若再假设 `PrimeInverse.Cancellation`，才可对所有充分大的偶数得出这个结论。`JointList.uniform` 还给出了对上述混合的统一检验。这里并未证明 U4 或合格替换的存在。下一节说明如何在 GRH 下得到额外估计。


## 表示数很少时，能否定位一个偏离临界线的零点？

仍以 $R(N)$ 表示和为 $N$ 的**有序**素数对数，中点计一次。这里 $R(N)$ 与式 (2) 的 $R$ 不同。记 $L=\log N$、$\ell=\log L$，$F(N)=N\ell^2/L^3$、$E_j=\sqrt N L^j$，并令

$$
Q(N)=\min\{N,\sqrt N\exp(2\ell^2)\}.
$$

固定非负整数 $a$。用 $\mathcal Z_a(N)$ 表示存在导子 $3\le q\le Q(N)$ 的本原非主狄利克雷特征 $\chi$，使 $L(s,\chi)$ 有一个零点 $s=\beta+i\gamma$ 满足

$$
\tfrac12<\beta<1,\qquad
|\gamma|\le\frac{\sqrt N}{L^a},\qquad
(\beta-\tfrac12)L>a\ell. \tag{4}
$$

这里的 $L(s,\chi)$ 是狄利克雷 $L$ 函数。上界 $Q(N)$ 对任意固定的 $\varepsilon>0$ 最终小于 $N^{1/2+\varepsilon}$。

**无条件的二择一。** `U4Zero.alternative` 给出，任取固定的 $a$ 和实数 $B>0$，对每个充分大的 $N$，若

$$
R(N)\le E_{2a+19},
$$

则下列两件事至少发生一件。

1. $\mathcal Z_a(N)$ 成立。
2. 存在满足现行 U4 全部替换条件的 $D,A$，检验指数为 $2a+20$，而且 $|D|>BF(N)$。

例如 $a=1$ 时，进入二择一的门槛为 $\sqrt N L^{21}$，第二项的检验指数为 22。第一项要求零点在 $\operatorname{Re}s=1/2+\ell/L$ 的右侧，且高度不超过 $\sqrt N/L$。这个结论没有断言存在达到门槛的无穷多个偶数。

**对 U4 的意义。** 若现行 U4 成立，固定 $a$ 后可把 $B$ 取成 U4 在指数 $2a+20$ 下的上界常数。于是对于充分大的偶数，

$$
R(N)\le E_{2a+19}\quad\Longrightarrow\quad\mathcal Z_a(N).
$$

`U4Zero.forced` 核验了该推论。反过来，若有某个固定 $a$ 和无穷多个偶数同时满足上述表示数上界且不存在式 (4) 的零点，`U4Zero.refutation` 推出当前 U4 为假。这里导子、高度和实部三个限制使用同一个 $N$。

**与 GRH 的关系。** 另假设所有本原非主狄利克雷特征的临界带内零点都在临界线上，就能排除式 (4)。在该假设和现行 U4 同时成立时，`U4Zero.abundance` 和 `U4Zero.asymptotic` 给出

$$
\forall j\in\mathbb N,\quad
R(N)>\sqrt N L^j\quad\text{对所有充分大的偶数 }N.
$$

取 $j=0$ 即推出所有充分大的偶数都能写成两个素数之和。这里没有给出能够衔接有限验证的起点。

较早的 `PrimeInverse.Cancellation` 也可直接从狄利克雷特征的广义黎曼猜想（GRH）推出。`U4Zero.block_control` 给出指数 $d=2$。更精确地，在 GRH 下对每个 $\varepsilon>0$、所有充分大的 $N$，对每个 $x\ge1$、$32x\le N$、$1\le q\le N$ 和模 $q$ 的非主特征 $\chi$，都有

$$
\left|\sum_{x<p\le32x,\ p\ \mathrm{prime}}\chi(p)\right|
\le\varepsilon\sqrt{x}L^2.
$$

**依赖范围。** 这部分使用了官方仓库的[带符号显式公式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08448dac710a863aaefa784b2b31b7838b6d70f4/lean/Conjectures/EmberEdisonNumberTheory/LixiangPrimeDistribution/AnalyticNumberTheory/PrimeDistribution/SignedCharacterExplicitFormula.lean)、[零点加权计数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08448dac710a863aaefa784b2b31b7838b6d70f4/lean/Conjectures/Goldbach/JointThetaVariance/CharacterReciprocalOrdinates.lean)和[带 GRH 前提的特征和估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08448dac710a863aaefa784b2b31b7838b6d70f4/lean/Conjectures/Goldbach/JointThetaVariance/CharacterSumsUnderGRH.lean)。本次复核不导入该仓库的 `Main` 或 `ResearchSupport.GRH`。式 (4) 的二择一无须假设 GRH。上面的表示数下界保留 U4 和零点假设，两者均未在这里证明。

## 只检验指数 20，能把问题缩小到哪一类替换？

沿用上一节的 $L,\ell,F$ 和零点条件 $\mathcal Z_a(N)$。记 $T_N=\{p<N:p,\ N-p\text{ 均为素数}\}$，所以 $|T_N|=R(N)$。对整数 $n$ 加下面的条件，记为 $J_N(n)$。

$$
N-n\text{ 不是素数，且存在素数 }s\mid N-n,\quad
s\nmid N,\qquad L<s\le32L. \tag{5}
$$

这里 $s$ 可以随 $n$ 改变。考虑合格替换中满足以下条件的一类。

- **被删素数** $p$ 都满足 $N/64<p\le N/2$ 和 $J_N(p)$。
- **新增合数** $n$ 都满足 $N/4096<n\le N/4$ 和 $J_N(n)$。此外 $n=uv$，其中 $u<v$ 是两个素数，$v\le32\sqrt N L$。

称这一类为 $\mathcal B_N$。它保留了等基数、没有和为 $N$ 的数对以及全部特征检验。由式 (5) 和位置限制，被删素数的补数既非素数，也不在新增集里，因而 **$D_0=D$**。这些被删素数可以同时放回而不产生和为 $N$ 的数对。放回后不要求继续满足等基数和特征检验。

### 一个固定指数的子命题

用 $H_{20}$ 表示以下容量命题。存在统一常数 $B>0$，使每个充分大的偶数 $N$ 上、检验指数为 $20$ 的每组 $\mathcal B_N$ 替换都满足 $|D|\le BF(N)$。现行 U4 蕴含 $H_{20}$。该子命题仍未证明。

**无条件的两个方向。**

1. 如果所有充分大的偶数都有素数表示，则 $H_{20}$ 成立。理由是只要有一个表示，任何合格替换必须删掉至少一端，连中点也不例外。但这一端的补数是素数，违反式 (5)，所以这类替换根本不存在。
2. 固定 $B>0$。对每个充分大的 $N$，若 $R(N)=0$，则要么 $\mathcal Z_0(N)$ 成立，要么存在检验指数为 $20$ 的 $\mathcal B_N$ 替换，且 $|D|>BF(N)$。因此，若 $H_{20}$ 成立，每个充分大的无表示偶数都迫使式 (4) 在 $a=0$ 时出现零点。

**带零点假设的等价式。** 假设所有本原非主狄利克雷特征在临界带内的零点都位于临界线，第二条中的零点就不可能存在。于是

$$
H_{20}\quad\Longleftrightarrow\quad
\text{所有充分大的偶数都能写成两个素数之和}. \tag{6}
$$

上述零点假设只用在从左到右的推理中。`FixedCapacity.missing`、`FixedCapacity.forces_zero`、`FixedCapacity.from_goldbach` 和 `FixedCapacity.equivalent` 分别对应超界替换的二择一、零点推论、无条件方向和条件等价式。式 (6) 不涉及有限起点，也没有给出从 $H_{20}$ 推回完整 U4 的论证。

### 允许额外删掉全部表示端点

第二条来自一个适用于 $R(N)>0$ 的更强构造。要求 $T_N\subseteq D$，对 $D\setminus T_N$ 施加上面的被删素数限制，对全部 $A$ 维持相同的新增合数限制。记这一族为 $\mathcal B'_N$。

`FixedCapacity.alternative` 将上一节二择一中的替换限制到 $\mathcal B'_N$，两个指数仍为 $2a+19$ 和 $2a+20$。取 $a=0$，如果只对 $\mathcal B'_N$ 在指数 $20$ 证明了容量上界，那么所有充分大且没有 $\mathcal Z_0(N)$ 零点的偶数都满足 $R(N)>\sqrt N L^{19}$。这是 `FixedCapacity.abundant20` 的结论。$H_{20}$ 只涉及 $\mathcal B_N$，不能直接使用这条更强的推论。

构造中先限制素数与半素数的位置，再按补数在式 (5) 区间内的素因子加权。取整前从两边都移除权重为零的候选。修正两边数量时，只能补入 $T_N$ 中的素数，其余操作都取子集。因而最后仍保留两边的因子条件和位置限制。

**有限算例。** 取 $N=326$。删去 $T_N$ 的全部 13 个素数和额外的 $7$，加入

$$
\{10,14,21,22,34,35,39,46,51,58,62,65,74,77\}.
$$

它属于 $\mathcal B'_{326}$。例如 $326-7=11\cdot29$，$326-10=4\cdot79$。每个特征的误差由三角不等式直接控制在 $28$ 以内，足以通过指数 $20$ 的检验。可以单独放回 $7$。中点 $163$ 也是被删素数，放回它会产生 $163+163=326$。这组数据不属于 $\mathcal B_{326}$，也没有检验渐近上界。

## 把补数的素因子预先列出来，表可以有多长？

式 (5) 允许为每个元素另选一个素因子。现在给定一张表 $P$，其中每个元素都是满足 $L<p\le32L$、$p\nmid N$ 的素数，互不重复。记 $m=|P|$，$G=N\ell/L^3$，所以 $F=\ell G$。说 $P$ 覆盖 $S$，是指每个 $n\in S$ 都有某个 $p\in P$ 整除 $N-n$。同一个 $p$ 可以用于很多个 $n$。

**无条件上界。** 固定 $C\ge0$。对充分大的偶数 $N$ 和任意合格替换，$D,A$ 中各自被 $P$ 覆盖的元素数都至多为 $K_C mG$。这里 $K_C$ 只依赖 $C$。因此只要其中一侧被一张长至多 $K\ell$ 的表覆盖，就有

$$
|D|=|A|\le K_C K F. \tag{7}
$$

这张表可以看到替换之后再选。式 (7) 无须式 (5) 对补数非素的要求，也无须 $\mathcal B_N$ 的位置限制。证明中先对 $p\mid N-n$ 的元素计数。对核心中的新增元素，补数中 $p$ 的指数恰好为 $1$ 或 $2$ 的情形分别用同余类筛，补数被 $p^3$ 整除的情形直接计数。再用特征检验控制两边的计数差，最后对 $p\in P$ 求和。对应 `TagBound.limited`、`TagCover.per_list` 和 `TagCover.sharp`。

### 无表示时，能否按指定的表构造替换？

**无条件的二择一。** 对每个充分大的偶数 $N$，若 $R(N)=0$，则或者 $\mathcal Z_0(N)$ 成立，或者对**每一张**满足 $1\le m\le\ell^2$ 的上述素数表，都存在一组检验指数为 $20$ 的 $\mathcal B_N$ 替换，两侧都被这张表覆盖，且

$$
2^{-34}mG\le |D|=|A|\le K_{20}mG. \tag{8}
$$

`ListThreshold.threshold` 允许不同表对应不同的替换。在没有表示且没有上述零点的条件下，式 (8) 说明最大规模在常数因子内正比于表长。它没有证明存在任意大的无表示偶数。表的供给本身足够，`TwistLevels.many` 给出至少 $2048\ell^2$ 个可选素数。

更一般地，固定非负整数 $a$。若充分大的 $N$ 满足 $R(N)\le E_{2a+19}$ 且没有 $\mathcal Z_a(N)$，则对上述范围的每张表，都能在 $\mathcal B'_N$ 中达到式 (8) 的下界，检验指数为 $2a+20$。这时要求表覆盖 $D\setminus T_N$ 和 $A$，允许 $T_N$ 的全部素数另行删除。见 `ListThreshold.alternative`。

**下界里的一次对数增益。** 取 $64^j\le L<64^{j+1}$。对于每个 $b=64^i$、$0\le i<j$，从以下区间取素数 $u,v$。

$$
\frac{\sqrt N}{4096b}<u\le\frac{\sqrt N}{128b},\qquad b\sqrt N<v\le32b\sqrt N.
$$

各层的较小素因子区间互不相交，乘积都落在要求的位置。`ManyLayers.stack` 将它们合并，得到至少 $N\ell/(8192L^2)$ 个候选乘积。再按表长选放大次数 $t$，保证 $m\le8192\cdot4^t$ 且 $t=0$ 或 $2048\cdot4^t\le m$。`TagBuild.prescribe` 在取整和调整基数后仍保留指定表的覆盖条件。这里的常数便于复核，未经优化。

### 长度刚超过 $\log\log N$ 时的条件等价式

固定每个 $N$ 的一张表 $P_N$，只要求它对充分大的 $N$ 合法。令 $H_{20}(P)$ 表示在 $H_{20}$ 中只考虑两侧同时被 $P_N$ 覆盖的替换。此处先固定整列 $P_N$，再对替换作全称量化。

- 如果对充分大的**无表示偶数**都有 $|P_N|\le K\ell$，则 $H_{20}(P)$ 成立。由式 (7) 和有表示时 $\mathcal B_N$ 为空可知。这个方向无需零点假设。
- 固定 $B>0$。对于充分大的无表示偶数，若 $\mathcal Z_0(N)$ 不成立且 $|P_N|>(2^{34}B+1)\ell$，则有一组两侧都被 $P_N$ 覆盖的 $\mathcal B_N$ 替换，检验指数为 $20$，且 $|D|>BF$。只需截取长度 $\lfloor(2^{34}B+1)\ell\rfloor$ 的子表用式 (8)。因此原表长在这一步没有上限。

在式 (6) 的零点假设下，得到

$$
H_{20}(P)\quad\Longleftrightarrow\quad
\exists K>0,\quad |P_N|\le K\ell\quad\text{对所有充分大的无表示偶数成立}. \tag{9}
$$

尤其当 $|P_N|/\ell\to\infty$ 时，哪怕比值增长得很慢，$H_{20}(P)$ 也与渐近哥德巴赫命题等价。见 `ListThreshold.sufficient`、`ListThreshold.overflow`、`ListThreshold.exact_threshold` 和 `ListThreshold.above`。当比值趋于无穷时，式 (7) 本身就无法再提供统一常数。

## 允许合数除数和分数权重

另一个无条件估计适用于现行 U4 的所有合格替换。令 $X=\lfloor N^{1/16}\rfloor$，对每个 $1\le d\le X$ 任取实数 $0\le w_d\le1$，包括合数下标。令 $\varphi$ 为欧拉函数，定义

$$
W=\sum_{d\le X}\frac{w_d}{\varphi(d)},\qquad
M_w(S)=\sum_{n\in S}\min\left(1,\sum_{\substack{d\le X\\ d\mid N-n}}w_d\right).
$$

每个元素最多计一次。例如，若 $6$ 和 $10$ 都整除某个补数，给它们各赋权 $1/2$ 就能把这个元素计满。对固定的 $C\ge0$ 和充分大的偶数，`FractionalCover.estimate` 同时给出

$$
\max\{M_w(D),M_w(A)\}
\le 32c(C+259)\,GLW + \frac{4N}{L^4},
\qquad c(x)=6\cdot 2097152\cdot(2(x+1)+12)+1. \tag{10}
$$

如果任意一侧的每个元素都计满且 $LW\le K\ell$，则 `FractionalCover.sharp` 给出 $|D|\le(32c(C+259)K+4)F$。权重可依赖于 $N,D,A$。式 (10) 还允许部分覆盖，此时从总数中减去已计入的量，就是仍需控制的余量。

**为什么是 $\varphi(d)$？** 对补数能被 $d$ 整除的核心元素 $n$，令 $u=(N-n)/d$。让同余类筛的平移参数 $x$ 遍历模 $d$ 的全部剩余类，共有 $\varphi(d)$ 个使 $\gcd(x+u,d)=1$。这些平移在整除 $d$ 的筛素数处都能通过检验，在其他筛素数处保留 $n$ 原来的剩余类。平移不改变周期平均值。`AveragedRow.progression` 因此能一并处理与 $d$ 有公因子的商。`FractionalCover.transfer` 再用全部模数的误差和控制删除侧，用模 $1$ 的误差控制核心外的新增元素。每侧只计一次总误差。

### 用合数除数只覆盖一半，能省多少？

式 (10) 允许在看到一组替换之后再选权重，甚至允许放弃部分元素。对式 (8) 的构造，这种灵活性能否把成本降低一个数量级？下列两个估计给出相同的量级。

**上界。** 对任意合法表 $P$，取 $w_d=\mathbf 1_{d\in P}$。充分大时整张表都在 $[1,X]$ 内，且每个 $p\in P$ 满足 $\varphi(p)=p-1\ge L/2$。因此 $LW\le2m$，原来被表覆盖的每个元素都计满。见 `CoverCost.prime_cover_cost`。

**下界。** 设 $N$ 是充分大的偶数，$R(N)=0$ 且 $\mathcal Z_0(N)$ 不成立。对每张 $1\le m\le\ell^2$ 的合法表，可以选择一组满足式 (8) 的替换，使得对式 (10) 允许的**任意**权重，只要 $M_w(D)\ge |D|/2$ 或 $M_w(A)\ge |A|/2$，就有

$$
LW\ \ge\ \frac{m}{2^{41} c(279)}. \tag{11}
$$

事实上，式 (8) 的下界给出 $mG/2^{35}\le\max\{M_w(D),M_w(A)\}$。充分大时 $4N/L^4\le mG/2^{36}$，将它从式 (10) 扣除即得式 (11)。`CoverCost.half_cover_cost` 把可能出现的零点保留为二择一的第一项。这里没有假定现实中存在任意大的此类偶数。

因此在该构造上，即使只要求一侧的总计分达到该侧元素数的一半，成本仍与用整张表覆盖两侧同阶。若在这些条件下 $m/\ell$ 趋于无穷，改用小合数除数与分数权重也不能使 $LW=O(\ell)$。这项限制针对式 (10) 的覆盖方法。它不能排除其他上界方法，也不提供 U4 的反例。

**仍缺哪一步？** 还没有证明任意合格替换都有满足上述成本限制的覆盖，或能用别的方法把未计入的余量统一压到 $O_C(F)$。式 (9) 给出受限情形的条件等价关系，无法直接补上这一步。

## 检验指数可以从 20 降到哪里？

固定 $\varepsilon>0$，把式 (6) 的检验指数换成 $2+\varepsilon$，其余条件保持不变。也就是说，仍以 $\mathcal B_N$ 为对象，仍要求存在统一常数 $B$ 使 $|D|\le BF$。记这个上界命题为 $H_{2+\varepsilon}$。在式 (6) 的零点假设下，`NearTwo.equivalence` 给出

$$
H_{2+\varepsilon}\quad\Longleftrightarrow\quad
\text{所有充分大的偶数均有素数表示}. \tag{12}
$$

对预先指定的合法表列 $P_N$，式 (9) 同样可以把指数换成 $2+\varepsilon$。特别是表长与 $\ell$ 的比值趋于无穷时，要求两侧都被这张表覆盖，仍有式 (12) 的等价关系。见 `NearTwo.exact_threshold` 和 `NearTwo.above`。从右到左仍然无须零点假设。

检验指数越小，允许的误差越小，需要控制的替换就越少。式 (12) 说明，在上述假设下，哪怕只控制这个更小的范围也足够。这里 $\varepsilon$ 在 $N$ 之前固定，不能令它等于零，也没有证明式 (12) 左侧的容量上界。

### 只需考虑哪些导子？

对固定非负整数 $a$，沿用式 (4) 对零点的实部、高度及偏离临界线距离的限制。把导子范围换成 $q\in\mathcal Q$ 且 $q\ge3$，记所得存在性命题为 $\mathcal Z_a(N;\mathcal Q)$。特征仍须本原且非主。

给定实数 $M\ge1$ 和一张由式 (7) 所述素数组成的表 $P$。令 $h=\lfloor\sqrt{M\ell}\rfloor$。从原题所检验的模数出发，按下式构造集合。

$$
\begin{aligned}
\mathcal Q_0 &= \{1,\ldots,\lfloor\sqrt N\rfloor\},\\
\mathcal Q_{i+1} &= \mathcal Q_i\cup\{pq:p\in P,\ q\in\mathcal Q_i\},\\
\mathcal Q(N,M,P) &= \mathcal Q_h .
\end{aligned}
$$

允许重复乘同一素数。这个集合对取正约数封闭，所以从一般特征降到本原特征时不会离开该集合。设 $|P|\le M\ell$。对任意固定 $\delta>0$ 和充分大的 $N$，有

$$
\begin{aligned}
|\mathcal Q(N,M,P)| &\le \sqrt N(1+|P|)^h \le \sqrt N L^\delta,\\
\max \mathcal Q(N,M,P)&\le \sqrt N(32L)^h
\le \sqrt N\exp(2\ell\sqrt{M\ell})\le N .
\end{aligned}\tag{13}
$$

第一行限制不同导子的数量，第二行限制导子本身的大小。不能据此断言每个导子都小于 $\sqrt N L^\delta$。见 `Focus.closed`、`Focus.size`、`Focus.short`、`Focus.max_level` 和 `Focus.width`。

**无条件的二择一。** 记 $\sigma=\min(\varepsilon,1)/2$。对充分大的 $N$，若 $R(N)\le\sqrt N L^{2a+2+\sigma}$，则对每张 $1\le |P|\le M\ell$ 的上述表，至少满足以下一项。

1. $\mathcal Z_a(N;\mathcal Q(N,M,P))$ 成立。
2. 存在检验指数为 $2a+2+\varepsilon$ 的 $\mathcal B'_N$ 替换，表覆盖 $D\setminus T_N$ 及 $A$，且 $|D|\ge |P|G/2^{34}$。

`FineList.alternative` 先给定表，再给出二择一。不同表可以对应不同的零点或替换。若 $R(N)=0$，则 $T_N$ 为空，两侧都受表约束。

**假设现行 U4 的推论。** 对给定的 $a,\varepsilon$，取 U4 在指数 $2a+2+\varepsilon$ 的常数 $B$。令 $M=2^{34}B+1$，就能排除表长为 $\lfloor M\ell\rfloor$ 时的第二项。因此，上述范围内每个充分大的少表示偶数，**每张**这个长度的合法表都必须在自己的导子集合中出现式 (4) 那样的零点。`Pinpoint.obstruction` 同时验证这种表存在。这里未证明零点真的存在，也未排除第一项。这条结果缩小了检验指数与导子范围，式 (4) 前后使用的表示数门槛也随之改变。

### 指数怎样降下来的？

用第十版的素数区间取候选。每个区间 $(x,32x]$ 都有 $x^2\ge\sqrt N$，所以 $\log x\ge L/4$。对所需导子排除了上面的零点以后，分部求和中的 $1/\log x$ 让单个非主特征素数和的界降为常数倍的 $\sqrt x L^{a+1}$。两组素数相乘得到的误差至多为常数倍的 $\sqrt N L^{2a+2}$。合并乘积集合只额外乘上 $O(\ell)$。

给定表长 $m\le M\ell$，选择的放大次数 $t$ 满足 $4^t\le M\ell$，故 $2^t\le h$。每次使用一次同余条件，只需多乘一个表内素数，所需模数都在式 (13) 的集合里。放大误差因子为 $8^{2^t}/8$。当 $M$ 固定时，它乘上 $O(\ell)$ 仍小于任意固定正次幂的 $L$，因此有余量完成取整、补入表示端点和调整基数。见 `LocalStrip.recover`、`NarrowLayers.supply`、`Focus.transfer` 和 `FineScale.enough`。

## 只指定一个补数的公因子

另一种限制是要求同一整数 $m$ 整除一侧所有补数。允许合数 $m$。令

$$
V=LG=\frac{N\ell}{L^2},\qquad
\mathcal D(N,m)=\{q\ge1:q\mid mr\ \text{对某个整数 }1\le r\le\sqrt N\}.
$$

例如 $m=3$ 时，只需考虑不超过 $\sqrt N$ 的模数和它们的三倍。对一般 $m$，导子属于 $\mathcal D(N,m)$ 当且仅当 $q/\gcd(q,m)\le\sqrt N$。这个描述可直接从整除条件得到。

**无条件上界。** 固定 $C\ge0$。对充分大的偶数和任意合格替换，若 $1\le m\le L^2$，且 $m$ 整除删除侧或新增侧的全部补数，则

$$
\varphi(m)|D|\le (32c(C+259)+4)V. \tag{14}
$$

这里的 $c$ 与式 (10) 相同。`LaneBound.price` 不要求 $m$ 与 $N$ 互素，也不要求元素有特定位置。式 (14) 在 $\varphi(m)\ge L/(K\ell)$ 时直接给出 U4 的目标量级，$K>0$ 固定。

**构造与上界匹配的情形。** 现要求 $2\le m\le L^2$ 且 $\gcd(m,N)=1$。记 $\mathcal L_N(m)$ 为下述附加限制。

- 被删素数位于 $(N/64,N/2]$。
- 新增合数位于 $(N/4096,N/4]$，等于两个不同素数的乘积，较大素因子至多为 $32\sqrt N L$。
- $m$ 整除两侧的全部补数。

若 $N$ 是充分大的无表示偶数，则或者 $\mathcal Z_0(N;\mathcal D(N,m))$ 成立，或者存在检验指数 $2+\varepsilon$、满足 $\mathcal L_N(m)$ 的合格替换，且

$$
\frac{V}{32768}\le \varphi(m)|D|\le (32c(261+\varepsilon)+4)V. \tag{15}
$$

这是 `LaneBound.sharp`。构造只筛选 $n\equiv N\pmod m$，特征检验所需的新模数为 $mr$，降到本原特征后导子落在 $\mathcal D(N,m)$。原集合中有素数表示时必须至少删去一个端点，但对这类替换，$N-d\ge N/2>m$ 且 $m\mid N-d$，所以删除端点的补数不可能是素数。此时 $\mathcal L_N(m)$ 中没有合格替换。

**可变模数的分界。** 预先给定任意条件 $P(N,m)$，只检验符合 $P(N,m)$ 的上述互素模数。对指数 $2+\varepsilon$，在式 (6) 的零点假设下，`LaneBound.threshold` 将这类替换的统一容量上界等价地化为

$$
\exists K>0,\quad L\le K\varphi(m)\ell \tag{16}
$$

对每个充分大的无表示偶数及每个符合条件的模数成立。式 (16) 推出容量上界的方向无须零点假设。如果不存在符合条件的模数，该目标处的全称条件自动成立。

### 固定模数还可以用更低的指数

固定整数 $m\ge2$，只考虑 $\gcd(m,N)=1$ 的偶数。在式 (6) 的零点假设下，`Dilution.fixed` 给出

$$
\begin{aligned}
&\mathcal L_N(m)\text{ 在指数 }1+\varepsilon\text{ 下满足统一容量上界}\\
&\quad\Longleftrightarrow
\text{所有充分大且与 }m\text{ 互素的偶数都有素数表示}.
\end{aligned}\tag{17}
$$

若 $m$ 为偶数，右侧没有待检验的目标。取 $m=3$ 则右侧恰好检验模 6 余 2 或 4 的充分大整数。它没有处理 6 的倍数。

**无条件的中间结果。** 设 $s=\min(\varepsilon,1)/4$。若充分大的偶数 $N$ 无表示、$\gcd(m,N)=1$ 且没有 $\mathcal Z_0(N;\mathcal D(N,m))$，则可在指数 $1+\varepsilon$ 下构造满足 $\mathcal L_N(m)$ 的合格替换，且

$$
32768\varphi(m)|D|\ge L^sG. \tag{18}
$$

两侧抽取权重同时乘 $L^s/L$，特征和误差与期望基数都按相同比例缩小。固定 $m$ 时，$L^s/\ell$ 趋于无穷，式 (18) 仍足以超过任意预先指定的 $BF$。`Dilution.alternative` 和 `Dilution.fixed_zero` 分别给出构造与必要的零点条件。

**仍缺的估计。** 式 (14) 在 $\varphi(m)$ 较大时有用，但对固定小模数，它给出的上界仍多出数量级为 $L/\ell$ 的因子。式 (12) 与式 (17) 没有补上这个缺口。现行 U4 还包括两侧补数都没有统一公因子的替换，仍缺对全部替换有效的统一上界。

## 两侧分别用不同的除数表，能否合并上界？

以下式 (19) 至 (21) 均不假设零点位于临界线，也不要求替换落在式 (5) 的区间内。仍记 $L=\log N$、$\ell=\log L$、$F=N\ell^2/L^3$ 和 $V=N\ell/L^2$。本节的表可以看到替换之后再选。

### 两张带权表

用有限表 $P$ 覆盖删除侧，用 $Q$ 覆盖新增侧。元素是正整数，可以是合数。约定 $m\in P$ 和每个 $\operatorname{lcm}(m,r)$（$m\in P,r\in Q$）都不超过 $\lfloor N^{1/16}\rfloor$。给 $m$ 权重 $u_m\in[0,1]$，给 $r$ 权重 $v_r\ge0$。覆盖是指每个元素的补数从整除它的表项获得的权重之和至少为 1。设

$$
J(P,Q)=\sum_{m\in P}\sum_{r\in Q}
 \frac{u_m v_r}{\varphi(\operatorname{lcm}(m,r))}.
$$

**无条件上界。** 只需 $Q$ 覆盖 $A$，就有

$$
\sum_{d\in D}\min\left(1,\sum_{\substack{m\in P\\m\mid N-d}}u_m\right)
 \le 32 c(C+259)V\,J(P,Q)+\frac{4N}{L^4}. \tag{19}
$$

若 $P$ 还覆盖 $D$，左侧就是 $|D|$。因此 $LJ(P,Q)\le K\ell$ 时，$|D|\le(32c(C+259)K+4)F$。若任意跨表的两个模数都互素，$J$ 恰好等于 $(\sum_{m\in P}u_m/\varphi(m))(\sum_{r\in Q}v_r/\varphi(r))$。表内不需要两两互素。

证明先用原题的特征检验，把删除侧的加权计数转到新增侧的筛后子集。对每个 $m$ 单独计数。一个补数既是 $m$ 的倍数也是 $r$ 的倍数，当且仅当它是两者最小公倍数的倍数。由 $Q$ 的覆盖条件可以对这些计数求和。最后对每个最小公倍数使用同余类上界。转移误差只在第一次转移时计入。见 `CrossCover.refine_row`、`CrossCover.weighted`、`CrossCover.estimate`、`CrossCover.sharp` 和 `CrossCover.coprime`。

### 素数表的交集

现在表项都是式 (7) 的合法素数，权重全为 1。不同素数贡献 $1/((p-1)(r-1))$，相同素数只贡献 $1/(p-1)$。于是

$$
L^2J(P,Q)\le 4|P|\,|Q|+2L|P\cap Q|. \tag{20}
$$

若 $P$ 覆盖 $D$、$Q$ 覆盖 $A$，且 $|P|\,|Q|\le K L\ell$、$|P\cap Q|\le H\ell$，则

$$
|D|\le\big(32 c(C+259)(4K+2H)+4\big)F.
$$

例如两张表互不相交时，可以各有 $\lfloor\sqrt{L\ell}\rfloor$ 项。式 (7) 单独控制一侧时只允许 $O(\ell)$ 项。两张表完全相同时，共同项的贡献仍然存在。见 `CrossCover.overlap` 和 `CrossCover.pair_bound`。

### 只覆盖可以放回的删除

可以为每个 $p\in P$ 分别选一张合法素数表 $R_p$。把 $r\in R_p$ 记成有序对 $(p,r)$。令

$$
e=\sum_{p\in P}|R_p|,\qquad b=|\{p\in P:p\in R_p\}|.
$$

定义两个可直接计数的漏项。

- $X$ 是 $D_0$ 中没有被 $P$ 覆盖的元素数。这里 $D_0$ 是可同时放回的删除集。
- $Y$ 是有序对 $(p,a)\in P\times A$ 的个数，要求 $p\mid N-a$、$N-a$ 不是素数，而且 $R_p$ 中没有素数整除 $N-a$。同一个 $a$ 可以因不同的 $p$ 被计入多次。

**带漏项的上界。** 对每个固定 $C\ge0$，存在 $B_C>0$，使充分大的偶数上每组合格替换、每组上述表都满足

$$
\begin{aligned}
e\le K L\ell,\quad b\le H\ell \quad\Longrightarrow\quad
|D|\le X+Y+
  \big(B_C+32c(C+259)(4K+2H)+5\big)F .
\end{aligned}\tag{21}
$$

这里 $B_C F$ 控制 $D\setminus D_0$。如果 $N-a$ 是素数且 $p\mid N-a$，则必有 $a=N-p$，每一行至多一项。所有行加起来至多 $|P|$，充分大时至多 $F$。余下的补数只需在命中的行里查第二个因子。可取 $r=p$，这种用法在 $b$ 中单独付费。未命中第一张表的新增元素没有任何附加要求。`NeighborRows.count`、`NeighborRows.uncovered` 与 `NeighborRows.bound` 还允许合数表，代价改为对所有指定的有序对求 $1/\varphi(\operatorname{lcm}(p,r))$ 之和。

例如，若 $P$ 覆盖 $D_0$，每个命中 $p$ 的非素补数还命中某个 $r\in R_p$，则 $X=Y=0$。只要上述两个计数在预算内，就得到原题要求的量级。见 `NeighborRows.graph_bound` 和 `NeighborRows.closed`。这允许两侧都没有统一公因子。尚未证明每组替换都能选到使 $X+Y=O_C(F)$ 且满足预算的表。

## 检验指数可以随目标一起变化

本节重新使用式 (5) 定义的 $\mathcal B_N$。给定实函数 $C(N)$，把误差上限写成 $\sqrt N L^{C(N)}$。记 $H[C]$ 为下述统一上界。存在统一的 $B>0$，对所有充分大的偶数，每组满足该检验的 $\mathcal B_N$ 替换都有 $|D|\le BF$。它保留了原题中的全部模数和特征，只在替换上增加位置、素因子与补数限制。

**有条件的等价式。** 假设本原非主狄利克雷特征的 $L$ 函数在临界带内的零点都在临界线上。若预先选定的 $C(N)$ 满足

$$
C(N)\sqrt{\ell}\longrightarrow+\infty ,
$$

则 `MovingExponent.equivalence` 给出

$$
H[C]\quad\Longleftrightarrow\quad
\text{所有充分大的偶数都是两个素数之和}. \tag{22}
$$

- 对任意固定 $\varepsilon>0$ 都可以取 $C(N)=\varepsilon$。`AllPositive.equivalence` 也直接证明了这个版本。
- 取 $C(N)=1/\sqrt{\sqrt{\ell}}$ 时，误差上限为 $\sqrt N\exp(\ell^{3/4})$。指数趋于零。这个上限最终小于每个预先固定的 $\sqrt N L^\varepsilon$，但与 $\sqrt N$ 的比值仍趋于无穷。见 `MovingExponent.tends_zero`、`MovingExponent.example_grows` 和 `MovingExponent.example_iff`。
- 原题对每个固定指数给出常数和起点。对趋于零的非负指数，取原题指数 1 即可推出相应受限上界，无须在无穷多个指数之间交换量词。反向从渐近哥德巴赫到 $H[C]$ 也无须零点假设，理由与式 (6) 相同。
- 式 (22) **没有给出** $C(N)=0$ 或 $C(N)=O(1/\sqrt{\ell})$ 的全体偶数版本，也没有证明 $H[C]$。

### 两表交集的分界

预先指定两列合法素数表 $P_N,Q_N$，限于 $\mathcal B_N$ 中删除侧被 $P_N$ 覆盖、新增侧被 $Q_N$ 覆盖的替换。假设在充分大的无表示偶数上有 $|P_N|\,|Q_N|\ll L\ell$。对任意固定的 $\varepsilon>0$，在式 (22) 的零点假设下，

$$
\begin{aligned}
 &\text{上述双表替换在指数 }\varepsilon\text{ 时满足统一容量上界}\\
 &\quad\Longleftrightarrow\quad
 |P_N\cap Q_N|\ll\ell\quad\text{在充分大的无表示偶数上成立}.
\end{aligned}\tag{23}
$$

由右至左直接使用式 (20)，这个方向无须零点假设。由左至右只需在交集内构造两侧都被覆盖的替换。若交集长度除以 $\ell$ 趋于无穷，则无须预设长度乘积的条件，左侧就与渐近哥德巴赫等价。见 `AllPositive.exact_threshold`、`TwoLists.exact_threshold` 和 `TwoLists.above`。

### 如何限制零点的高度？

对固定正整数 $k$，用 $\mathcal W_k(N;U)$ 表示存在导子 $q\ge3$、$q\in U$ 的本原非主狄利克雷特征，其 $L$ 函数有一个零点 $\beta+i\gamma$ 满足

$$
1/2<\beta<1,\qquad |\gamma|^k\le\sqrt N. \tag{24}
$$

这里没有对 $\beta-1/2$ 另设正的下界。任意预先固定的 $\delta>0$，可以先选 $k$ 使 $1/(2k)\le\delta$。这时只需考虑 $|\gamma|\le N^\delta$，起点允许依赖 $k$。这与式 (4) 对偏离临界线的距离另加下界的情形有区别。

**无条件的二择一。** 固定 $M\ge1$ 和 $\varepsilon>0$。当 $N$ 充分大，$R(N)\le\sqrt N L^{\min(\varepsilon,1)/2}$ 时，对每张合法表 $1\le |P|\le M\ell$，至少满足以下一项。

1. $\mathcal W_k(N;\mathcal Q(N,M,P))$ 成立，导子集合沿用式 (13)。
2. 存在检验指数 $\varepsilon$ 的 $\mathcal B'_N$ 替换，$P$ 覆盖 $D\setminus T_N$ 和 $A$，且 $|D|\ge |P|G/2^{34}$。

对满足式 (22) 增长条件的变指数，表示数门槛可换成 $\sqrt N\exp((7\sqrt M+1)\sqrt\ell)$。这是 `SmoothTransfer.variable_tests`、`MovingExponent.size` 与 `MovingExponent.budget` 给出的组合。常数 $7$ 用于控制迭代权重的系数，没有声称最优。

**容量上界迫使零点出现的范围。** 若假定 $H[C]$ 成立，取其常数 $B$，令 $M=2^{34}B+1$。对每个固定正整数 $k$ 和每个充分大的无表示偶数，存在长为 $\lfloor M\ell\rfloor$ 的合法表。每一张这个长度的合法表都必须在自己的导子集合内出现式 (24) 的零点。因为此时 $\mathcal B'_N$ 退化为 $\mathcal B_N$，第二项会使 $|D|>BF$。见 `MovingExponent.obstruction`。这里 $M$ 在 $k$ 之前选定。假定完整 U4 时，`LowZero.obstruction` 还给出了上述固定正指数的少表示版本。没有据此判定实际零点是否存在。

### 为什么减少误差后仍有足够多的素数？

1. **平滑窗口。** 在对数坐标放置固定光滑函数 $g$，使 $0\le g\le1$，支撑包含在 $[0,\log32]$，在 $[\log2,\log30]$ 上等于 1。对 $N^{1/4}\le x\le N/32$，在 $(x,32x]$ 内给素数 $p$ 权重 $(\log p/L)g(\log p-\log x)$。中间区间的切比雪夫函数下界保证总权重至少为 $10x/L$。
2. **平滑显式公式。** 使用官方项目的 `GoldbachR581.mangoldtSum_eq_full_zero_sums`，对平移前的窗口取 $4+k$ 阶衰减。平移引入 $x^\beta$。排除式 (24) 后，低处零点贡献中的这个因子至多为 $\sqrt x$。高处有 $\sqrt x\le\sqrt N<|\gamma|^k$，可用多出的 $k$ 阶衰减吸收。剩下的变换模长在第 $j=\lfloor|\gamma|\rfloor$ 层至多为 $O_k(\sqrt x/(j+1)^4)$。导子至多为 $N$ 时，这层含重数计数为 $O(L(j+1)^2)$。总和绝对值因此为 $O_k(\sqrt x L)$。除去素数幂、换成本原特征并除以 $L$ 后，得到 $O_k(\sqrt x)$。
3. **取整和相乘。** 取整时用总权重控制指数势函数。能选出素数集合 $S$，使 $8x\le |S|L\le256x$，指定非主特征在 $S$ 上的和仍是 $O_k(\sqrt x)$。主特征至多漏掉四个素数，因为 $q\le N$ 且 $p>x\ge N^{1/4}$。用 $4096xy=N$ 的两段构造素数乘积，再合并 $O(\ell)$ 段，误差为 $O_k(\sqrt N\ell)$。主特征的估计还使用 $y\le\sqrt N L$ 和每段的素数个数上界。
4. **覆盖和修复。** 第 $t$ 次迭代的误差放大至多为 $8^{2^t}/8$，并有 $4^t\le M\ell$。两侧最后一次取整各自可以控制在 $\sqrt N/100$ 以内。修复基数和补入表示端点后，误差不超过所用门槛的 21 倍。若 $C(N)\sqrt\ell\to\infty$，任意固定 $M$ 下最终都能通过检验。

对应 `SmoothWindow.envelope`、`SmoothWindow.primitive`、`MassRound.pick`、`SmoothWindow.every`、`SmoothStock.supply`、`SmallRound.supported` 和 `MovingExponent.boost`。零点假设只用于排除二择一中的零点分支。显式公式见[上游固定版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08448dac710a863aaefa784b2b31b7838b6d70f4/lean/Conjectures/Goldbach/GmSmoothedExplicitFormula.lean#L4416)。

## 指数恰好为零时，单模数能说明什么？

延续式 (15) 的 $\mathcal L_N(m)$。要求 $2\le m\le L^2$、$\gcd(m,N)=1$，两侧的补数都被同一个 $m$ 整除，同时保留素数和合数的位置及因子限制。对任意固定 $\varepsilon>0$，式 (16) 的分界和式 (15) 的同阶构造现在都可以把 $2+\varepsilon$ 换成 $\varepsilon$，零点分支可用式 (24) 和导子集合 $\mathcal D(N,m)$。见 `SmoothLane.sharp` 与 `SmoothLane.threshold`。

**平方根误差。** 现在取 $C=0$。对每个固定正整数 $k$ 存在 $J_k>0$，对每个充分大的无表示偶数和每个上述 $m$，或者 $\mathcal W_k(N;\mathcal D(N,m))$ 成立，或者有 $\mathcal L_N(m)$ 中的合格替换满足

$$
V\le J_k\ell\,\varphi(m)|D|,\qquad
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le\sqrt N. \tag{25}
$$

这里的误差界同时适用于原题所有模数和特征。该构造将两侧权重乘以相同的 $1/(W_k\ell)$，其中 $W_k$ 是与 $N,m$ 无关的正常数。取整前的特征和误差因此可压到 $\sqrt N/100$。与固定正指数的构造相比，下界少一个 $\ell$ 因子。见 `ExactRoot.alternative` 和 `ExactRoot.missing`。

由式 (25)，若对所有上述模数有统一的指数 0 容量上界，则排除相应零点后，在充分大的无表示偶数上有 $L\ll\varphi(m)\ell^2$。这只给出了必要条件，未证明它在变模数情形下也是充分的。

**固定模数。** 在式 (22) 的零点假设下，对任意固定 $m\ge2$，由 `ExactRoot.fixed` 得

$$
\begin{aligned}
 &\mathcal L_N(m)\text{ 的指数 0 统一容量上界}\\
 &\quad\Longleftrightarrow
 \text{所有充分大且与 }m\text{ 互素的偶数都有素数表示}.
\end{aligned}\tag{26}
$$

固定 $m$ 时 $L/\ell^2\to\infty$，所以无表示的情形不能一直出现。式 (26) 保留了式 (17) 的互素限制。例如 $m=3$ 时只处理模 6 余 2 或 4 的偶数。偶数模数给出空范围。

**所有单模数的联合限制。** 如果再假设对全部上述模数有同一个指数 0 容量上界，那么存在常数 $K\ge1$，每个充分大的无表示偶数都满足

$$
\prod_{p\ \mathrm{prime},\ p\le L/(K\ell^2)}p\ \mid\ N . \tag{27}
$$

否则可选一个足够小且不整除 $N$ 的素数代入式 (25)。`ExactRoot.small` 保留了该素数对应的零点分支，`ExactRoot.primorial` 在零点假设下给出整除结论。式 (27) 没有排除所有可能的例外。

## 各覆盖一半，离容量上界还有多远？

下面先证明两侧部分覆盖的无条件上界，再讨论这个上界的适用范围。记 $n=|D|=|A|$，$G=N\ell/L^3$，$F=\ell G$。沿用式 (7) 的合法素数表，每个表项都是 $(L,32L]$ 内不整除 $N$ 的素数。记

$$
h_P(S)=|\{s\in S:\exists p\in P,\ p\mid N-s\}|.
$$

例如 $N-s$ 同时被表内三个素数整除，$s$ 对 $h_P(S)$ 的贡献仍为 1。表可以根据替换来选。

### 两侧覆盖数的和

**无条件。** 对每个固定 $C\ge 0$，所有充分大的偶数上的全部合格替换满足

$$
\begin{aligned}
|P|\,|Q|&\le K L,\quad |P\cap Q|\le H\\
&\Longrightarrow\quad h_P(D)+h_Q(A)\le
 n+\big(32c(C)(4K+2H)+268\big)G .
\end{aligned}\tag{28}
$$

这里 $c$ 由式 (10) 给出。式 (28) 不要求两侧的覆盖比例相等。例如两侧分别覆盖 60% 和 55%，左侧至少为 $1.15n$。固定 $K,H$ 时就有 $n\ll_{C,K,H}G$。当 $n=0$ 时直接使用计数形式。

**证明中的计数步骤。** 任取 $U\subseteq D$、$W\subseteq A$ 及 $1\le q\le\lfloor N^{1/16}\rfloor$。使用上文同时记录余数和补数小素因子部分的标签 $\lambda_q$，记

$$
J=\{a\in A^\circ\cap W:\exists d\in U,\ \lambda_q(d)=\lambda_q(a)\}.
$$

先对 $U$ 出现过的全部标签使用一次 `ProfileTransfer.events`，再与 $W$ 取交集，得到

$$
|U|+|W|\le n+|J|+268N/L^5. \tag{29}
$$

计算 $J$ 只需存在一个同标签的 $d$。若赋予整数 $1\le m\le\lfloor N^{1/16}\rfloor$ 非负权重 $w_m$，使每一对标签相同的 $d\in U,a\in W$ 都满足 $\sum_{m\mid N-a}w_m\ge1$，则式 (29) 中的 $|J|$ 可以换成

$$
32c(C) L G \sum_m \frac{w_m}{\varphi(m)} .
$$

见 `PartialCover.cut` 和 `PartialCover.fractional`。只需对 $A^\circ$ 中的新增元素使用同余类上界，这里用的是 $c(C)$。

取 $U,W$ 为两表各自覆盖的部分。充分大时，所有不超过 $32L$ 的素数均在标签的检测范围内。因此 $a\in J$ 意味着存在 $p\in P,r\in Q$ 使 $\operatorname{lcm}(p,r)\mid N-a$。对这些最小公倍数求和，利用式 (20) 就得到式 (28)。见 `PartialCover.visible`、`PartialCover.sparse` 和 `PartialCover.pair`。

### 把式 (21) 的第二个漏项改成元素数

保留式 (21) 的 $P,R_p,e,b,X,Y$。固定一个允许的 $q$，令 $Y_q^*$ 只数满足以下三条的 $a\in A$。

1. $N-a$ 不是素数。
2. 存在被 $P$ 覆盖的 $d\in D_0$，使 $\lambda_q(d)=\lambda_q(a)$。
3. 不存在 $p\in P,r\in R_p$ 同时整除 $N-a$。

于是 $Y_q^*\le Y$。即使 $a$ 在若干行找不到第二个因子，只要有一行找到，它就不计入 $Y_q^*$。在 $e\le KL\ell,\ b\le H\ell$ 时，

$$
|D|\le X+Y_q^*+\big(B_C+32c(C)(4K+2H)+269\big)F . \tag{30}
$$

令 $U$ 为第二条中允许的全部删除，从 $A$ 中去掉上述例外和形如 $N-p$ 的至多 $|P|$ 个元素得到 $W$，再用式 (29)。前文的 $B_C F$ 仍用于控制不可恢复的部分。见 `PartialCover.refinement` 和 `PartialCover.unique_bound`。式 (30) 可以在所有允许的 $q$ 上取最小值。它减少了漏项的重复计数，两式中的常数不同。

### 超过一半多少才够？

给定整数 $1\le k\le\ell$ 和实数 $\delta\ge0$，可以随 $N$ 变化。以下用 $\mathcal P(k,\delta)$ 表示存在两张合法素数表满足

$$
 |P|\,|Q|\le L,\qquad |P\cap Q|\le 2k+1,\qquad
 \min(h_P(D),h_Q(A))\ge (1/2+\delta)n . \tag{31}
$$

**高于分界时的无条件上界。** 式 (28) 给出 $2\delta n\le (320c(C)+268)kG$。只要 $\ell\delta\ge b k$，其中 $b>0$ 固定，就有

$$
 n\le \frac{320c(C)+268}{2b}\,F . \tag{32}
$$

见 `PartialCover.marginal` 和 `PartialCover.above`。例如 $k=1$ 时最多共用三个素数，两侧都覆盖 $1/2+b/\ell$ 即可。这个上界适用于满足式 (31) 的所有合格替换，无须式 (5) 的位置限制。

**受限问题的精确分界。** 将式 (22) 的 $\mathcal B_N$ 再限于满足式 (31) 的替换。记相应的统一容量上界为 $H[C,k,\delta]$。设 $C(N)$ 最终有上界，且 $C(N)\sqrt\ell\to+\infty$。在式 (22) 的本原非主特征零点假设下，

$$
\begin{aligned}
 H[C,k,\delta]\quad\Longleftrightarrow\quad
 &\exists b>0,\ \text{对所有充分大的无表示偶数 }N,\\
 &\ell\delta(N)\ge b\,k(N).
\end{aligned}\tag{33}
$$

右推左不需要零点假设。有表示时 $\mathcal B_N$ 为空，无表示时用式 (32)，检验指数取一个固定的非负上界即可。反向只用到 $C(N)\sqrt\ell\to+\infty$ 和零点假设。见 `PartialCover.sufficient`、`PartialCover.obstruction` 和 `PartialCover.exact_threshold`。

若 $\ell\delta/k\to0$，右侧等价于所有充分大的偶数都有素数表示。例如 $k=1$，把式 (32) 中超过一半的部分改成 $1/\ell^2$，则在该零点假设下，证明这个受限上界就足以推出渐近哥德巴赫。检验指数可以取任意固定 $C>0$，也可以取 $\ell^{-1/4}$。见 `PartialCover.tiny_iff`、`PartialCover.fixed_iff` 和 `PartialCover.moving_iff`。式 (33) 没有断言存在无表示偶数。

**反向构造如何拆表。** 若一张表 $T$ 已覆盖两侧，从空表开始逐项取前缀，首次有一侧达到一半时停下。把这个前缀给达标的一侧，把从最后加入的那一项开始的后缀给另一侧。加入最后一项之前两侧均未达标，故后缀足够覆盖另一侧的一半。两表至多共享这一项。空集合可另行直接处理。

若某侧仍未达到 $3/4$，该侧至少还有四分之一未被覆盖。下次可从 $T$ 中选一项，新覆盖至少该侧总数的 $1/(4|T|)$。各再选至多 $k$ 项，共同项至多增至 $2k+1$。这个推理允许每个元素有多个可选的因子。对给定的容量常数 $B>0$，取 $M=2^{34}B+1$、$|T|=\lfloor M\ell\rfloor$。充分大时 $|T|^2\le L$。若无表示且 $\ell\delta\le k/(4M)$，原先的超界构造也满足式 (31)，除非遇到式 (24) 的零点。见 `PartialCover.bisect`、`PartialCover.gain`、`PartialCover.make_lists` 和 `PartialCover.affordable`。

## 每对只删一个端点，表示数能推到哪里？

令 $T_N=\{p<N:p,\ N-p\text{ 均为素数}\}$，$R(N)=|T_N|$ 按顺序计数。取

$$
 T_N^+=\{p\in T_N:2p\ge N\}.
$$

**有限计数。** 每个无序素数对只取较大端，两个数相等时取一次。任何满足无配对条件的替换都要在每对中删掉至少一个端点。于是

$$
 |D\cap T_N|\ge |T_N^+|,\qquad 2|T_N^+|\le R(N)+1 . \tag{34}
$$

例如 $N=10$ 时 $T_N=\{3,5,7\}$，选择 $\{5,7\}$ 同时截断 $3+7$ 和 $5+5$。只要新增的合数都严格小于 $N/2$ 且补数非素，删除 $T_N^+$ 就足以消除全部数对。等基数和特征检验仍要分别处理。见 `OrientedRepair.minimum`、`OrientedRepair.high_cost` 和 `OrientedRepair.shape_high`。

**新的受限命题。** 允许 $R(N)>0$。要求 $D\cap T_N=T_N^+$，只对 $D\setminus T_N^+$ 和 $A$ 施加式 (5) 及 $\mathcal B_N$ 的位置与分解条件。对**全部** $D,A$ 保留原来的等基数、无配对和特征检验，并要求式 (31)。记这类替换的统一容量上界为 $H^+[C,k,\delta]$。与式 (33) 左侧不同，已有表示时这类替换未必被排除。

设 $1\le k\le\ell$，$\ell\delta/k\to0$，$C(N)$ 最终有上界且 $C(N)\sqrt\ell\to+\infty$。令 $E=\sqrt N L^{C(N)}$。

**有条件的表示数下界。** 若 $H^+[C,k,\delta]$ 成立，并且本原非主狄利克雷特征的临界带内零点均在临界线上，则对每个固定的 $0<\eta<1$，所有充分大的偶数都满足

$$
 R(N)>(1-\eta)\,E . \tag{35}
$$

例如固定 $C>0$，只在 $k=1,\delta=1/\ell^2$ 的这类替换上证明容量上界，再使用上述零点假设，就得到 $R(N)>(1-\eta)\sqrt N L^C$。同一检验指数下，旧的平滑估计取表示数门槛 $\sqrt N L^{\min(C,1)/2}$。式 (35) 使用了新的端点条件，两种容量假设的适用集合不同。见 `OrientedRepair.abundance`、`OrientedRepair.from_full` 和 `PartialCover.fixed_abundance`。

**不假设零点位置时的结论。** 预先固定 $B\ge1$、正整数 $j$ 和 $\eta>0$。取 $M=2^{34}B+1$。对充分大的 $N$，若 $\ell\delta\le k/(8M)$ 且 $R(N)\le(1-\eta)E$，则每张长度为 $\lfloor M\ell\rfloor$ 的合法表 $T$ 都满足以下两项之一。

- 在由 $T$ 生成的导子集合内出现式 (24) 的零点，所用高度条件为 $|\gamma|^j\le\sqrt N$。
- 存在上一段规定的替换，有 $|D|>BF$，且 $T$ 同时覆盖 $D\setminus T_N^+$ 和 $A$。式 (31) 的覆盖比例仍按 $|D|$ 和 $|A|$ 计算。

这种长度的表确实存在。`OrientedRepair.alternative` 和 `OrientedRepair.forced` 给出了这一步。若假设上述受限容量上界，就能对足够大的 $B$ 排除第二项。再加上零点假设才能排除第一项。

**误差如何分配。** 令 $H_M=\sqrt N\exp((7\sqrt M+1)\sqrt\ell)$。把取整后的两侧大小和特征和误差限制在 $3H_M$ 内。强制加入 $T_N^+$，再从较大一侧删减到两侧等大。若取整时的共同误差上限为 $e$，修正后的特征差至多 $5e+2|T_N^+|$。代入式 (34)，所需预算至多

$$
 15H_M+1+R(N).
$$

对固定 $M$，$15H_M+1=o(E)$，可以把剩下的预算给表示端点。受限构造给出 $n>BF$，同时 $8ME\le G$ 最终成立。因而 $|T_N^+|/n\le 1/(8M\ell)$，拆表时增加的覆盖量足以补偿这部分未覆盖的端点。见 `OrientedRepair.correct`、`OrientedRepair.lift`、`OrientedRepair.savings` 和 `OrientedRepair.preserve`。

**仍然缺少的证明。** 式 (30) 没有排除大批可恢复删除在第一张表以外的情形，也没有给出对残余新增数的统一上界。式 (32) 需要额外的覆盖条件。式 (33) 的等价关系和式 (35) 的条件推论都未证明相应的受限容量命题。现行 U4、零点假设、渐近哥德巴赫和强哥德巴赫猜想均未由此得到证明。

## 检查范围与版本

[第十三版 U4 研究源码与复核脚本](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/84649edce9aecae938ab3c1dfc0e682f5a72a387/research/u4-capacity/lean) 已单独归档。该目录包含 94 个 Lean 研究模块和验证说明，未包含官网私密题解。以下为本地验证结果。

- 在 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 下重编 94 个本地模块，核对 1,195 条定理声明，含辅助引理。另为 v2 题面检查了一个直接推论。公理检查只出现 `propext`、`Classical.choice`、`Quot.sound`。
- 零点相关结果使用官方仓库 `08448dac710a863aaefa784b2b31b7838b6d70f4` 的 317 个上游模块。本次逐份核对上游源码摘要并复用此前编译的上游模块。上游内部声明未计入上述数量。
- 新增 19 个模块，共 59 条声明，逐模块通过 `leanchecker` 回放。独立有限检查包括 57,600 组覆盖参数、36,324 个素数端点子集、612,535 组基数修正参数和 35,072 组漏项比较。有限算例不判定零点或渐近起点。
- 下列 SHA-256 供将来比对。题面按 JSON 中 `statement` 字段解码后的 UTF-8 原文计算，不追加换行。源码按文件原始字节计算。

| 对象 | SHA-256 |
| --- | --- |
| 现行 U4 题面 | `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a` |
| #9652 提案题面 | `1a2bfe476aa5585296e44bb061c8f416c11f3a6f445ca53a9c2be782aad00d54` |
| `GoldbachCertificates.lean` | `173be6830ee27748869a187bbcbf6fb5e7f5bb8d6f552a611fbbb05134b7d052` |
| `GoldbachDensity.lean` | `28e0d162c1fba79a66935ac200d22bf13e4735c6fc7b9692de8af4036eec6397` |
| `GoldbachFree.lean` | `a73649a5e5a2e50570bdba3188ae004e58ee083ab9110e9955abb1e18028dc67` |
| `GoldbachWindow.lean` | `9c3c1d5ce864e1868580b7b5d97ec01b48a1b43feefec3ac085b20f064cca57d` |
| `GoldbachProfile.lean` | `1791b68f53ce522e838414ffdfbe13cf27b6065baf8ffcffc298efb75df66734` |
| `GoldbachSlices.lean` | `eb019a3107e7468d6d6d0565e88b98ef8ee3d002d0b4ed0b49080ad62e8d3ab0` |
| `GoldbachInverse.lean` | `af3a3f60b244d775aee898d688d31cf068b3f81e5873a07973ee4fe298498ddf` |
| `GoldbachDual.lean` | `3e22d2bf96361d93c3934c81376891defa7d1810661c34dd0e6ac31d0e581613` |
| `GoldbachSparse.lean` | `7b790e13e4996df1f309dc7c9c63214a52204af00737b953ec228c29b5f0c93c` |
| `GoldbachPairs.lean` | `ad9e6922ff26b1607caad5dfd0874be970b76c28b2228666fbef3b4f6e969b88` |
| `GoldbachEdge.lean` | `c5ba1729cb46a60e0884594075661d0cf5b6c138ecb6f8da49fcde54c26154c1` |
| `GoldbachMix.lean` | `23ae2e7514e1dc7c830caa00cfe11bc99a2e0849a9fa605088f3a0cba488d714` |
| `GoldbachJoint.lean` | `61758d24729bf8cd8df6b42f9dbdee0e0865eca43e47d7de952b609a5be90c4a` |
| `GoldbachPack.lean` | `f18c554f352f9d849366c850afedb143e3fdd0760a5e4779a94b4d26c6a48123` |
| `GoldbachExample.lean` | `c9be403ecc07f868644bbd92848cbaba91d1b7b638dcb962cd4d95739ff32a81` |
| `GoldbachPsi.lean` | `cb317b9a418931643b1305422fdae116908e2c8e8ebc3fd1d6bf4072ca1d1060` |
| `GoldbachNarrow.lean` | `b624d206821db657f34f7aebcd5d2f578d43c130f0b0f3360427cc2c92500aec` |
| `GoldbachStrip.lean` | `a00fa88a33f5671069dfde7df0b768a9892f4109fe4d1d8971ba54beca2a86eb` |
| `GoldbachZero.lean` | `1deb1768c0d02fe3ba1e9a3da849ca2dd33be22ff99aa5215ab3097987a64ee0` |
| `GoldbachSupport.lean` | `6c4742f4be1f917592aaf5b099a0d1f3e582576f7b879ced7774bd6b025664a7` |
| `GoldbachFrame.lean` | `6ff6a36f4edd94aa8363b17c93b92d14efff17bae62a8f4683afd583cb5df007` |
| `GoldbachMarked.lean` | `1a8980f9c112add1fdc7ae232d41d49480f4c02477dd7e870a72bacb92797881` |
| `GoldbachFixed.lean` | `b111dca77377f929909e656ba1b4a5db4c3cfb04637639e5cd6c54da16046951` |
| `GoldbachDivisor.lean` | `677d5630e77e5297af5f4396d7a02fdf4c938440172f6e6e07d6fa784ae14232` |
| `GoldbachTag.lean` | `fa3bcbb5e5bc95ca1e66754b570f94cb4d016a4349bf078494cc959033358955` |
| `GoldbachCover.lean` | `2baf525af29c05f7ea0c5c2b9ec7592ba2200eb08f1e3a31b2175343441c2a72` |
| `GoldbachLayers.lean` | `cb5fe819bbb644efa962eadb6eacbfe42bae50f1a5bcdf707153a94769dc92f6` |
| `GoldbachTune.lean` | `047e1b1349b2b6e0442f191f9d7c57c05840a2789026878a851931a964feb35f` |
| `GoldbachPrescribe.lean` | `94b9b1476f84d81b8ee9ff4b9d0aff40b2c9dbad2a1d277d3ba06e67f59aec16` |
| `GoldbachThreshold.lean` | `80c897fdba4148e0f2a985c566c10075d842d72cc8fa788fa55c17bbca7eda3b` |
| `GoldbachTranslate.lean` | `1e96e6fb314dfa8bf6686080878a469a58d33bc80cf6b52ab6390f27d3125b11` |
| `GoldbachFamily.lean` | `400c807fdcd11b7fab3276d743dc43b0bf42fba708743e8f2b646f1d5aec4701` |
| `GoldbachThresholdCheck.lean` | `8b5eee03ec97c65cead4ff11fab3fc1d0e59ef9d4704ca665a4e7469591e9496` |
| `GoldbachLocal.lean` | `2f4b6cebdfff29e862abd1c63009c0cf40d70ce7ea41dc6252e5546e323edc8f` |
| `GoldbachStock.lean` | `c0997d0e94ff7342f6c3257539e73004c544052bee21a8b201809d2c6e2d06f6` |
| `GoldbachReserve.lean` | `12e14cba25e45bcb7a1930cc79efa6d15bad27f44edb3395d48cc820d69d3e97` |
| `GoldbachAccuracy.lean` | `b7c6280de209279508d180a5e2f2e46f96eb78fb12e294d63de052e136d2ba9e` |
| `GoldbachChannel.lean` | `158557c6d77768bbfffbfa6ddedd3a195fe650a006b4b273dd2267b9a8a72099` |
| `GoldbachOne.lean` | `a7a4b645fefd54117957e73be5763b1d992966b08ca54f1dc1211531b88cee29` |
| `GoldbachLane.lean` | `786c6896f467506ee98e303775db6d45a22449fdffefd33b4b1a9a8f4ee97d3a` |
| `GoldbachCriterion.lean` | `f08dc74a37d9ac28e36e7e6b94e7f448eb5b851dfe1205f79e7acf6c1c447b73` |
| `GoldbachFocus.lean` | `f77e93f82b1bec1108ba2b827db1a35a20ad7c989dc777719b18ad2d003836b4` |
| `GoldbachPropagate.lean` | `47ba6878a97a874d5d01bd930908b8525a55e13cbf41fc339a5e2dab3df3b725` |
| `GoldbachWidth.lean` | `ed6cde7313ebd61d192346d9278e5f697dd31d48ae8cc03845b369899752b12a` |
| `GoldbachFine.lean` | `4ff3ecb7a3cdcff5fee5eec3c4365bc84992ae5b6b691429b5633cf7be74c63d` |
| `GoldbachPinpoint.lean` | `8cab0eef82481275cea0fdcf8557d37ad52f8e1f4906dd1f21d1e3a3a379e625` |
| `GoldbachNearTwo.lean` | `d61e44d76d2523c5126e9d4bc51fda6cb65660063e6f2d0e5a86912fe1f2274d` |
| `GoldbachDilution.lean` | `c48967c3dcf38d6c48f57df0188b188c10314c1794b4db22d717636a5758cd00` |
| `GoldbachNearOne.lean` | `27f14443b245260905fc4692459d7047d496c8a74ba4de1ec57ec2905cf6b473` |
| `GoldbachBump.lean` | `00184d4f063717e1e81e3d9d5a177713ef303b2506dcbd6889e82083093f5544` |
| `GoldbachTail.lean` | `e07806431876f22de6a7c74796b1e84b04424479f3caa1ce881cb66929634325` |
| `GoldbachSlabs.lean` | `ea21fa452681deebb4a9b5d37f035d780739e74d099b24af857434be27b1a1b3` |
| `GoldbachSmoothPrimes.lean` | `b4c423588d690abf95bcebeb8a323dc4c9d669702f663ce0d3bdb1860800cc50` |
| `GoldbachVariance.lean` | `3878e5030eb8d8518446ba7827f4ec53747c26903301860b434451265b65181e` |
| `GoldbachSample.lean` | `6bf094e6e2679115b49b0f9b7f47eeab19bb8775e1cdc8ebed1b6e7218febd8b` |
| `GoldbachSmoothPair.lean` | `0874842d0b720479032e5f1fe39b3744433745ac744e971ad4f233257ea52cd9` |
| `GoldbachSmoothPool.lean` | `2fcda94f266e69fabb4a2621aa489baed3431188affd89c314555b7db2257e85` |
| `GoldbachFineRound.lean` | `d9a6e219b85fc1b6ce340a7971d7c5fee429bd0dbecd88332d18485e6634e64b` |
| `GoldbachSmoothBudget.lean` | `368a6d78f363d0c72445501af1f3b655490c352a586f604e5ae4d69eed8be99d` |
| `GoldbachSmoothList.lean` | `7e3e15c57216562d15629aaa64b8d89ed5fef09a764ec1fffab46a3a2488261d` |
| `GoldbachLowZero.lean` | `77ed7b25524e2d26a76a51f3cfc4d34fd763f310afcbeff18c1537b2917b552c` |
| `GoldbachAllPositive.lean` | `d4266254dcafd24412ba8afe786d31280a889a19de6b57cb4171e3e81b71a20e` |
| `GoldbachSmoothLane.lean` | `2cdddd85364f28fd128632c7ff65183d51a26bce780c20ebfc75eaccb67fb701` |
| `GoldbachExactRoot.lean` | `a74518f68d6e0880962db86a30888723209c8e9e570edfc0681eaa171f7ae737` |
| `GoldbachEndpoint.lean` | `b0e009af3702368f4e6edc312f120cb2a2e978b50a5dd87f9007d8c3c2e77175` |
| `GoldbachPrimorial.lean` | `0cb5aa621cde1ff83c69417a30d55b48c06a51965974cd9dcbc17647141caf1e` |
| `GoldbachCrossCover.lean` | `e7e2fe96e7bca44042d5492545a3cafb5b0e0128fcc652ffe1a61c0926f42bb9` |
| `GoldbachJointCost.lean` | `3c638558e5764fc17ee8b68aef5804590606d4eccac24f650ae8dbb6d7e4194d` |
| `GoldbachOverlap.lean` | `9a428b1c0325699fb874d9a9e7aba0ed71ea3302b542f6ad0f2bdd14538d05de` |
| `GoldbachIntersection.lean` | `3f18034ffa6901cee1d5e097e09ca9a9f1d81a619943b93241493d26517cc11f` |
| `GoldbachNeighbors.lean` | `7835a4e3fc4667c8359ba245d162947e29fef543536bfcf1a64dec2381dc60a5` |
| `GoldbachLeak.lean` | `c483a067181afa278e6c5661db26a39243d6a1a48a3d52a655d36040a6a0f391` |
| `GoldbachGraph.lean` | `9a958fc6896c4c2b2d7b29a944f18e2c9c93c010d96f4546823f5afea56ce338` |
| `GoldbachDrift.lean` | `00be212c2a0472a1207bd7db0d1a15a256254dec7deae2cb5fdcb6f2adabaa6e` |
| `GoldbachVanishing.lean` | `0a837fe33b6df0311c61eed69d6fde153b6971d6900f297ec268720e459494c2` |
| `GoldbachContact.lean` | `5a71439e92eb1e1965059eb0e5868c187e656b0ef7f53301a2ca0221ca6af8d7` |
| `GoldbachPrice.lean` | `363cccf92fac3dd20bb2bb65e679aec702693a445de4930ec4a55cf1f0fb7cfa` |
| `GoldbachSurplus.lean` | `96afcabb0dfaa5c413db4b6e624e215bd07fb0bb5664dddc4825875170a05a98` |
| `GoldbachVisible.lean` | `4920c5bc48c1ce2335dc339f445daa6ef4326a5c9fc2df3204fbe214a497ab80` |
| `GoldbachBisect.lean` | `a6fabef31631bda86ee54bac6543e9341bdfff619569a8dc12acfecab4d4e115` |
| `GoldbachGain.lean` | `ee3cb0effca742d1033ecfd3d349c87e918647c0d532951b441cdacdbcd1ef71` |
| `GoldbachQuota.lean` | `822b7f78ff6b50572f7ab65d3e7c0d378320532e5b1a5dd3d04bd31536cec3b5` |
| `GoldbachAbove.lean` | `58f527d6870a87717345cb731caf47312b7dfcabcb55816d552429fceba7e8d1` |
| `GoldbachBoundary.lean` | `e51d3782d1b74b5239c58f5f67c2cb501667aa940d89fac47cab6e5657318cf7` |
| `GoldbachOrient.lean` | `af6dfadb66b932d1bd10f9a161f5f2cea0f8066f81a99ca83257a3ae39beadbb` |
| `GoldbachRepair.lean` | `8f22504a97144723a55d72b082695ea3f56455a0e593046e7082f4e512d10e2f` |
| `GoldbachFramed.lean` | `1ac3ca751b27d4247114b24148d25a99ed5ad2ed6a6f4ed4ec9ee54518ca965e` |
| `GoldbachRefill.lean` | `c526a9d6c51dadf648bb617adeb21ab495a6224c9bd07998e9c61588ce399015` |
| `GoldbachRoom.lean` | `8b30f56f06f90308a4daaa1084f8a8fc0c008418fb3a1a2a61a51e91eb7296dd` |
| `GoldbachBuffer.lean` | `2ae761836003d6ae9d0031906f91c9a8299da68fdcf1f0dcf5d8a35d1b3c959e` |
| `GoldbachNearFull.lean` | `498f0c516e355c0f6ded0d4a236b2fc7bd1fd5ac0d452806a98e23f96d3476da` |
| `GoldbachAbundance.lean` | `a922a39c4d851f6f075a913749014aa7dc0c197b3eed89a7d92d2072ca90c289` |
| `GoldbachHalf.lean` | `c632c63814df8b29e86dbcb4639c35fc51210e34d144105edb102054d8a423fd` |
| `GoldbachUnique.lean` | `67e63eb53352cac1cbf219dbfdcd9c6099ffa926da444d013c2a868d37b4dc25` |
| `U4PrimeComplement.lean` | `0e6fede3920fb06abb5a39d94778ab5734ece147cfdf35cde8df844f805ada89` |
