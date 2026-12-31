# U4 第二十一版 · 两列共同覆盖多少个非零余数类

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [第二十版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/650fc60383ebaf30badc9c3425387b1512aefcc0/research/u4-capacity/lean/PEELING.md) · [计数判据](GoldbachProductThreshold.lean) · [素数个数下界](GoldbachProductGrowth.lean) · [同一批例外](GoldbachProductCommon.lean) · [剩余命题](GoldbachProductRemaining.lean)

**U4 仍开放。** 本版证明，如果删除集大到超过下文给出的界，那么有很多个素数 $p$，使两列在模 $p$ 下共同覆盖几乎所有非零余数类。每列中各类的元素个数也有下界。对每个这样的 $p$，至多允许一个例外余数，选定后两列及所有筛选轮次共用。

具体地，记 $L=\log N$、$\ell=\log L$。满足上述条件的素数个数严格大于

$$
\exp\left(\frac{1}{2048}\sqrt{\frac{L}{\ell}}-1\right)-1 .
$$

对每个固定的 $a>0$，这个下界最终超过 $(\log N)^a$。常数很保守，没有给出可用于实际计算的起始 $N$。结论是对潜在大删除集的必要条件。尚未证明这种共同覆盖不可能发生。

## 1. 题设与两列

固定 $C\ge 0$。对充分大的偶数 $N$，从小于 $N$ 的素数中删除 $D$，加入等量的合数 $A\subseteq[2,N)$。新集合中不能有两个数相加等于 $N$，包括把同一个数用两次。对每个 $1\le m\le\sqrt N$、每个模 $m$ 的狄利克雷特征 $\chi$，要求

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|
 \le \sqrt N\,L^C .
$$

称这样的替换为合格替换。记

$$
F=\frac{N\ell^2}{L^3},\quad V=\frac{N\ell}{L^2},\quad
\epsilon=\frac{N}{L^4},\quad t=\lfloor e^{L/512}\rfloor,\quad
Y=e^{L/(64\ell)}.
$$

[正式命题](GoldbachCertificates.lean)要求对全部合格替换证明 $|D|\ll_C F$。本版允许任选 $S\subseteq D$。初始左列 $S_0=S$，右列 $T_0$ 是 $A$ 中能写成两个素数乘积 $rs$ 且满足以下条件的元素，允许 $r=s$。

$$
\sqrt N/L^{C+74}<r\le s<\sqrt N L^{C+74}.
$$

[沿用第二十版的迭代](GoldbachPeelLoop.lean)。固定非负整数 $b$。对两列中的每个元素 $n$，考察每个素数 $p\le Y$，选出与 $n$ 模 $p$ 同余的一行。若有超过 $b$ 个奇素数 $q\le t$、$q\ne p$，使这一行在模 $q$ 的每个非零余数类里，左列人数都超过 $N/(L^3(p-1)(q-1))$，右列人数都超过该值的一半，就通过这个 $p$ 的检验。保留通过所有 $p$ 的元素，两列同步更新。至多 $|S_0|+|T_0|$ 轮后两列都[稳定](GoldbachPeelFixed.lean)。

## 2. 跨列选择稀少余数

左列取第 $i$ 轮，右列取第 $j$ 轮，允许 $i\ne j$。记 $c_p(U,r)$ 为 $U$ 中模 $p$ 余 $r$ 的元素个数。对整数 $1\le k\le\ell/10$，令

$$
w(p)=\frac{N\ell}{L^3(p-1)}+\frac{F\log p}{Lp}.
$$

如果 $1\le r<p$ 且

$$
k\min\{c_p(S_i,r),c_p(T_j,r)\}\le w(p),
$$

就称 $r$ 为稀少余数。可以逐个余数选择人数较少的那列。

例如模 5 时，假设稀少的门槛为 1。下面两列各自只有一个稀少余数，合在一起能找到两个。

| 非零余数 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: |
| 左列人数 | 0 | 3 | 4 | 3 |
| 右列人数 | 3 | 0 | 4 | 3 |
| 两列中的较小值 | 0 | 0 | 4 | 3 |

任选素数集合 $B\subseteq\{p\le Y\}$，其中每个 $p$ 都有至少 $k$ 个不同的稀少余数。令 $E(B)=\prod_{p\in B}p/(p-1)$。本版使用的显式常数为

$$
\begin{aligned}
a_C &=6(2(C+264)+12),\qquad c_C=2097152\,a_C,\\
P_b &=\min\{2^{b+2},16(1+\log(b+2))\},\\
B_{C,b}&=151+10c_CP_b,\quad d_C=2048a_C,\quad e_C=2a_C+44,\\
K_{C,b}&=B_{C,b}+5+d_C+e_C .
\end{aligned}
$$

[ProductThreshold.by_set 和 sharp](GoldbachProductThreshold.lean) 证明

$$
\boxed{\ |S|\le (B_{C,b}+5)F+d_C\frac{V}{E(B)^k}+e_C\epsilon\ } .
\tag{1}
$$

由 $V/F=L/\ell$ 可见，只要 $E(B)^k\ge L/\ell$，就得到 $|S|\le K_{C,b}F$。取 $S=D$、$b=0$ 时，该条件已足以给出 U4 要求的上界。取 $k=2$ 时，只需 $E(B)\ge\sqrt{L/\ell}$。式 (1) 对所有 $i,j$ 同时成立，常数不依赖于轮次或 $k$。


## 3. 大集合必须保留的余数类

假设 $|S|>K_{C,b}F$。令 $\mathcal P_Y$ 为不超过 $Y$ 的素数集合。在两列都稳定后，把稀少非零余数不足 $k$ 个的素数 $p\in\mathcal P_Y$ 收入 $G_k$。集合随轮数递减，各余数的人数只能减少。因此 $p\in G_k$ 当且仅当左、右任取轮数 $i,j$ 都满足稀少余数不足 $k$ 个。[ProductPersist.exactly](GoldbachProductPersist.lean) 给出了这个等价关系。

更强的是，对每个 $p\in G_k$ 可取**同一组**例外 $R_p$，其大小小于 $k$，并且对所有 $i,j$ 和 $1\le r<p$、$r\notin R_p$ 都有

$$
c_p(S_i,r)>w(p)/k,\qquad c_p(T_j,r)>w(p)/k.
$$

取稳定时的稀少余数即可，见 [ProductCommon.witness](GoldbachProductCommon.lean)。允许 $R_p$ 依赖于 $p,S,b,k$。

在式 (1) 中取稳定时的 $B=\mathcal P_Y\setminus G_k$，得到 $E(B)^k<L/\ell$。再用 $E(B)E(G_k)=E(\mathcal P_Y)$、$E(\mathcal P_Y)\ge L/(128\ell)$ 以及 $E(G_k)\le16(1+\log(1+|G_k|))$，得

$$
\ell E(\mathcal P_Y)^k<L E(G_k)^k,\qquad
(L/\ell)^{k-1}<\big[2048(1+\log(1+|G_k|))\big]^k .
\tag{2}
$$

[ProductRich.count](GoldbachProductRich.lean) 和 [ProductPersist.many](GoldbachProductPersist.lean) 对全部允许的 $k$ 同时成立。[ProductGrowth.two 和 growing](GoldbachProductGrowth.lean) 给出两个推论。

* 取 $k=2$，每个素数至多例外一个非零余数，且 $|G_2|>\exp(\sqrt{L/\ell}/2048-1)-1$。
* 取 $k=\lfloor\ell/10\rfloor$，充分大时 $\ell\le20k$，于是 $(L/\ell)^{1/k}\le e^{20}$。此时 $|G_k|>\exp(L/(2048e^{20}\ell)-1)-1$。

两个下界都可以附加 $p>M$ 和 $p\nmid N$ 的要求，只要从右端减去 $M+2L$。这是因为不超过 $M$ 的正整数至多有 $M$ 个，$N$ 的不同素因子至多有 $2L$ 个，见 [ProductCommon.distant](GoldbachProductCommon.lean)。

## 4. 乘积筛如何给出式 (1)

### 4.1 任意排除表的计数界

给定有限素数集 $P$，每个 $p$ 上指定一组要避开的余数 $R_p\subseteq\{0,\ldots,p-1\}$。记

$$
\delta_p=|R_p|/p,\quad \Delta=\prod_{p\in P}(1-\delta_p),\quad
\lambda=\sum_{p\in P}\delta_p\log p,\quad \mu=\sum_{p\in P}\delta_p.
$$

写 $X=\lfloor e^{L/16}\rfloor$。取整数 $z>1$，要求 $z^2\le X$ 且 $2\lambda\le\log z$。若 $U\subseteq D$ 或 $U\subseteq A$，全体元素均避开排除表，且全在模 $m$ 的同一行 $d\bmod m$，则 [ProductLimit.without_mass](GoldbachProductLimit.lean) 给出

$$
|U|\le\frac{2a_C(N\ell/L)\Delta+(2a_C+20)\epsilon}{m}.
\tag{3}
$$

这里要求 $1\le m\le X^2$、约数个数 $\tau(m)\le L^{22}$、$m$ 与 $\prod_{p\in P}p$ 互素，并可选 $0\le d<N$ 落在一个固定例外集以外。对给定替换，同一个例外集适用于所有这些选择，其大小至多 $N/L^5$。[ProductGlobal.bound](GoldbachProductGlobal.lean) 在 $m=1$ 时消去了对 $d$ 的要求。

### 4.2 短周期展开与均方

给 $J\subseteq P$ 分配权重

$$
\pi_J=\prod_{p\in J}\delta_p\prod_{p\in P\setminus J}(1-\delta_p),
\qquad d_J=\prod_{p\in J}p.
$$

总权重为 1，$\log d_J$ 的加权均值为 $\lambda$，于是 $h=\sum_{d_J\le z}\pi_J\ge1/2$，见 [ProductWeights.half](GoldbachProductWeights.lean)。用 $I_p(n)$ 表示 $n\bmod p$ 落入 $R_p$ 的指示函数。构造

$$
f(n)=\sum_{d_J\le z}
\prod_{p\in J}(\delta_p-I_p(n))
\prod_{p\in P\setminus J}(1-\delta_p).
$$

任何避开排除表的 $n$ 都有 $f(n)=h$。在模 $\prod_{p\in P}p$ 的完整周期上取均值。不同 $J$ 的交叉项均值为零，因为至少一个素数只在其中一边出现，恰好贡献一个均值为零的因子。同一个 $J$ 的平方项均值为 $\Delta\pi_J$。由此得到 [ProductSum.second](GoldbachProductSum.lean) 和 [ProductMoment.bound](GoldbachProductMoment.lean) 中的估计

$$
\langle f^2\rangle=\Delta h,\qquad
\langle f^4\rangle\le e^{15\mu}.
$$

第四矩用 $\prod_{p\in P}(1-\delta_p+|\delta_p-I_p(n)|)$ 控制 $|f(n)|$。由唯一分解，$f$ 至多有 $z$ 项，每项绝对值至多 1，周期至多 $z$。[ProductSeries.interval](GoldbachProductSeries.lean) 把短周期展开用于有限区间，[ProductTransfer.transfer](GoldbachProductTransfer.lean) 用题设的特征和检验比较两列的平方权重。

先设 $\mu\le5\ell$。[ProductBand.core_bound](GoldbachProductBand.lean) 控制新增集合中较宽区间 $\sqrt N/L^{C+268}<r\le s<\sqrt N L^{C+268}$ 内的半素数。其余元素在合格行上至多有 $N/(mL^{113})$ 个，见 [ProductException.few](GoldbachProductException.lean)。[行内第四矩](GoldbachProductWindow.lean) 至多为 $2NL^{75}/m$，用柯西不等式得到[其余元素的平方权重](GoldbachProductTail.lean)至多为 $\epsilon/m$。合并后 [ProductEstimate.estimate](GoldbachProductEstimate.lean) 给出

$$
|U|h^2\le a_C(N\ell/L)\Delta h/m+5\epsilon/m.
$$

除以 $h^2$ 并用 $h\ge1/2$ 即可。若 $\mu>5\ell$，只保留部分素数，使总和介于 $4\ell$ 和 $5\ell$ 之间。新排除表的密度至多 $e^{-4\ell}=L^{-4}$，把这一项并入误差就得到式 (3)。

### 4.3 合并两列，计算代价

对于只涉及 $p\le Y$ 的任意排除表，记两列避开排除表的元素数之差为 $H$。这里先在原始 $D,A$ 上计算。[ProductMove.unrestricted](GoldbachProductMove.lean) 证明 $|H|\le11\epsilon$。当排除表总密度较小时，用[上一版的差值估计](GoldbachMaskCompare.lean)。总密度太大时，直接用[稠密排除表的剩余数上界](GoldbachProductHits.lean)。

在已避开一张表的元素中，命中另一张表的个数等于两次避开计数之差。因此一个并集只产生两次 $11\epsilon$ 的误差。再加上移去右列指定区间以外的元素所需的 $2\epsilon$，得到 [ProductMove.move](GoldbachProductMove.lean) 中的 $24\epsilon$。

[ProductPair.survivors](GoldbachProductPair.lean) 利用第二十版中能留到任意轮的两组元素。左列先扣去至多 $B_{C,b}F$ 个元素，余下元素没有不超过 $z=t^{16}$ 的素因子。现在对每个 $p\in B$ 挑出 $k$ 个稀少余数，逐个分给人数较少的列。右列的命中数通过上面的并集估计控制左列需要多扣去的元素数。[ProductScarce.assign 和 pay](GoldbachProductScarce.lean) 将两列被分配的命中数之和控制在

$$
\sum_{p\in B}k\cdot w(p)/k\le5F .
$$

剩下的左列元素避开所有素数 $p\le t$ 上的零余数，还要避开 $p\in B$ 上另选的 $k$ 个非零余数。对这张表，[ProductLevels.cost](GoldbachProductLevels.lean) 证明 $\lambda\le8\log t=\tfrac12\log z$。记 $\mathcal P_t$ 为不超过 $t$ 的素数集合。由 $1-(k+1)/p\le(1-1/p)^{k+1}$ 和 [ProductProfile.saving](GoldbachProductProfile.lean) 得到

$$
\Delta\le\frac{1}{E(\mathcal P_t)E(B)^k}\le\frac{1024}{L E(B)^k}.
$$

代入 $m=1$ 的式 (3) 并加回之前扣去的各项，[ProductJoint.joint](GoldbachProductJoint.lean) 就给出式 (1) 所需的估计。

## 5. 还缺哪一步

对任意 $Z\subseteq D$，以 $Z$ 为初始左列。记稳定时两列长度的较小值为 $u(Z)$。[ProductAlternative.alternative](GoldbachProductAlternative.lean) 证明下列情形至少有一种成立。

1. $u(Z)\le2K_{C,b}F$。
2. 对每个 $S\subseteq Z$、$2|S|\ge|Z|$，重新从 $S$ 开始筛选后，对每个允许的 $k$ 都有式 (2) 的两条不等式。

理由是 $u(Z)\le|Z|$。若第一项不成立，则每个这样的 $S$ 都满足 $|S|>K_{C,b}F$。这也说明为什么可以换初始左列。不同 $S$ 的素数集和例外余数可以不同。

[ProductRemaining.exact_remaining](GoldbachProductRemaining.lean) 将第二项加入[上一版剩余命题](GoldbachPeelRemaining.lean)的条件，并证明新命题与原题等价。要完成这条路线，还需在前面各版留下的条件和第二项同时成立时，证明 $u(Z)\ll_C F$（固定辅助参数）。目前对全部合格替换的一般上界为 $O_C(V)$，与目标相差 $L/\ell$。式 (2) 给出必要条件，尚不能排除这种稳定集合。U4 和强哥德巴赫猜想均未由本版解决。

## 6. 独立例子和复核方法

在素数 $2,3,5$ 上分别排除 $\{0\},\{0\},\{0,1\}$，取 $z=15$。模 30 剩下 $7,13,17,19,23,29$。此时 $\Delta=6/30$，$h=28/30$，完整周期均方为 $168/900$，等于 $\Delta h$。

[独立脚本](audit_products.py) 使用有限集合和整数计算。[检查结果](products-checks.json) 包括以下三组。

| 检查 | 范围 | 结果 |
| --- | --- | --- |
| 乘积和 | 模 2、3、5 上的 1,024 张排除表 | 65,536 个有序交叉项，8,192 次截断，30,720 次避开值核对 |
| 逐余数选列 | 模 3、5、7 上的 538,083 对非零余数计数 | 2,857,824 种计数与 $k$ 的选择中，373,936 种需要两列合用 |
| 同一组例外 | 有限模型中的 65,536 对初始集合 | 1,177,840 次跨轮比较 |

有限模型检查组合计算。上文的渐近结果由 Lean 证明。解压后在源码目录下用 Python 3.11 或更新版本运行

~~~bash
sha256sum -c products-SHA256SUMS
python3 -B audit_products.py
~~~

完整复核需要 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已安装依赖的 [Lake 项目根目录](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08448dac710a863aaefa784b2b31b7838b6d70f4/lean) 下，将路径换成实际解压路径，执行

~~~bash
python3 -B /path/to/Goldbach-Products/verify_products.py --kernel
~~~

[验证脚本](verify_products.py) 从源码按依赖顺序编译全部 173 个模块，检查 [1,192 条定理声明的公理依赖](products-axioms.txt)，并对 30 个新增模块执行内核回放。本版新增 90 条定理声明，包含辅助引理。此次公理依赖只涉及 `propext`、`Classical.choice` 和 `Quot.sound`。[编译记录](products-verification.txt) · [内核回放](products-kernel.txt) · [文件校验清单](products-SHA256SUMS)

2026 年 12 月 31 日核对时，Goldbach.tech 上的 U4 仍开放。官方题面表达式的 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`，与本地 `SemiprimeReduction.Published` 一致。173 个模块通过了官方命令行的本地辅助源码检查。没有向官网提交完整题解。
