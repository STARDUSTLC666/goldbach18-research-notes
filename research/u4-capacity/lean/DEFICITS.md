# U4 第二十二版 · 两列能有多少个人数偏少的余数类

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [第二十一版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/10e9282c21fe98a60160f5e66544b964cb233f9c/research/u4-capacity/lean/PRODUCTS.md) · [素数占比](GoldbachDeficitCoverage.lean) · [分组上界](GoldbachDeficitTail.lean) · [带权判据](GoldbachDeficitCertificate.lean) · [剩余命题](GoldbachDeficitRemaining.lean)

**U4 仍开放。** 本版把偏差集的一部分控制到了题目要求的量级。对于任一允许的模数，如果按同余类分组，组内很多非零余数的人数又显著偏少，那么所有这类组加起来只有 $O_C(N(\log\log N)^2/(\log N)^3)$ 个元素。对分布接近均匀的组，仍缺同样强的上界。

[DeficitCoverage.coverage](GoldbachDeficitCoverage.lean) 给出另一个直观结论。记 $L=\log N$，$\ell=\log L$，$Z=\lfloor\exp(L/(1024\ell))\rfloor$。假如初始删除子集超过下文给出的界，则在 $p\le Z$ 的全部素数中，**超过 $255/256$ 的素数**满足以下结论。

- 可以给 $p$ 指定少于 $4\log N$ 个例外非零余数。左右两列和所有筛选轮次都用这同一组例外。
- 其余每个非零余数在每轮的左列和右列都有元素，人数分别严格超过各自稳定列长度除以 $4(p-1)$。

所有结论都针对充分大的 $N$。没有给出实际计算所需的起始值。对 $p-1<4\log N$ 的小素数，单看这条人数结论可能没有约束力。第 4 节还给出了按比例限制例外余数的版本。

## 1. 原题、两列及尺度

固定 $C\ge0$。对偶数 $N$，从小于 $N$ 的素数中删去 $D$，加入等量的合数 $A\subseteq[2,N)$。新集合中任意两个数相加都不能是 $N$，包括把同一个数使用两次。对每个整数 $1\le q\le\sqrt N$ 和每个模 $q$ 的狄利克雷特征 $\chi$，要求

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le \sqrt N\, L^C.
$$

称此为合格替换。采用以下记号。

$$
F=\frac{N\ell^2}{L^3},\qquad V=\frac{N\ell}{L^2},\qquad
\epsilon=\frac{N}{L^4},\qquad
t=\lfloor e^{L/512}\rfloor,\qquad X=\lfloor e^{L/16}\rfloor.
$$

[原命题](GoldbachCertificates.lean)要求对所有合格替换证明 $|D|\ll_C F$。一般上界为 $O_C(V)$，且 $V/F=L/\ell$。

为说明两列的结论，沿用[迭代规则](GoldbachPeelLoop.lean)。固定非负整数 $b$，初始左列 $S_0=S$ 可取 $D$ 的任意子集。初始右列 $T_0$ 是 $A$ 中所有满足下式的半素数 $rs$，其中 $r,s$ 为素数。

$$
\sqrt N/L^{C+74}<r\le s<\sqrt N L^{C+74}.
$$

对当前任一列中的元素 $n$ 和每个素数 $p\le\exp(L/(64\ell))$，取两列里与 $n$ 模 $p$ 同余的元素。检查有多少个奇素数 $q\le t$、$q\ne p$，使这些元素在模 $q$ 的每个非零余数类里，左侧人数超过 $N/(L^3(p-1)(q-1))$，右侧人数超过这个值的一半。如果对所有 $p$ 都有超过 $b$ 个这样的 $q$，就保留 $n$。两列同时更新，有限轮后[稳定](GoldbachPeelFixed.lean)，记作 $S_\infty,T_\infty$。

本版中几个常数的精确关系如下。$B_{C,b}$ 由 [MaskStrong.bound](GoldbachMaskStrong.lean) 给出。

$$
\begin{aligned}
a_C&=6(2(C+264)+12),\qquad d_C=2048a_C,\qquad e_C=2a_C+20,\\
c_C&=d_C+2e_C,\qquad
K_{C,b}=B_{C,b}+13+2(c_C+10).
\end{aligned}
$$

开头的假设就是 $|S|>K_{C,b}F$。这些常数不依赖于 $N$、轮数或选出的余数类。

## 2. 从余数计数到分组上界

允许的模数 $m$ 满足 $1\le m\le X^2$ 且约数个数 $\tau(m)\le L^{22}$。取 $U\subseteq D$ 或 $U\subseteq A$。对 $p\le Z$、$p\nmid m$ 的素数，定义

$$
\begin{aligned}
c_p(U,r)&=|\{n\in U:n\bmod p=r\}|,\\
R_p(U)&=\{1\le r<p:4(p-1)c_p(U,r)\le |U|\},\\
M_m(U)&=\sum_{\substack{p\le Z\\p\nmid m}}\frac{|R_p(U)|}{p-1},\qquad
Q_m(U)=\exp\!\left(\frac{\min\{M_m(U),4\ell\}}4\right).
\end{aligned}
$$

$R_p(U)$ 包含空的余数类，也包含人数偏少的非空类。各素数可有不同数量的例外。例如 $|U|=16$、$p=5$，非零余数的均分人数是 4，人数为 0 或 1 的类都计入。若四类人数分别是 $0,1,6,9$，则该素数向 $M_m(U)$ 贡献 $2/4$。

**单组上界。** 若 $U$ 全在模 $m$ 的同一余数类中，[DeficitRate.local_bound](GoldbachDeficitRate.lean) 证明

$$
|U|\le \frac{c_C V}{\varphi(m)Q_m(U)}+2L\,|U\cap E|.
\tag{1}
$$

这里 $\varphi$ 是欧拉函数。[同一个集合](GoldbachDeficitClean.lean) $E$ 适用于该替换的左右两列、全部允许的模数以及任意子集，且 $|E|\le5\epsilon$。

**对所有组求和。** 现在 $U$ 可横跨多个余数类，写 $U_{m,r}=\{n\in U:n\bmod m=r\}$。[DeficitUniform.partition](GoldbachDeficitUniform.lean) 证明

$$
\sum_{r=0}^{m-1}|U_{m,r}|Q_m(U_{m,r})\le(c_C+12)V .
\tag{2}
$$

在与 $m$ 互素的 $\varphi(m)$ 个余数类上，把式 (1) 乘以各自的 $Q_m$ 再求和。由于 $Q_m\le L$，共同例外集总共贡献至多 $10L^2\epsilon$。对其余类，[DeficitNonunit.single 和 total](GoldbachDeficitNonunit.lean) 用主特征检验控制，贡献至多 $2L\epsilon$。这解释了为何式 (2) 右端的常数与 $m$ 无关。

令 $T=4\log(L/\ell)$。当 $M_m(U_{m,r})\ge T$ 时有 $Q_m(U_{m,r})\ge L/\ell$。由式 (2) 得到 [DeficitTail.tail](GoldbachDeficitTail.lean) 中的结论

$$
\boxed{\quad \sum_{r:\,M_m(U_{m,r})\ge T}|U_{m,r}|\le(c_C+12)F .\quad}
\tag{3}
$$

这个界对每个允许的 $m$ 分别成立。式 (3) 左侧所计的元素可以随 $m$ 变化。取 $m=1$ 时，若 $|U|>(c_C+12)F$，就必有 $M_1(U)<T$。

## 3. 式 (1) 的证明

### 3.1 排除任意多类

记 $P$ 为不超过 $t$ 且不整除 $m$ 的素数集合。选 $B\subseteq P$，对每个 $p\in B$ 任选非零余数集合 $R_p$。令 $\delta_p=|R_p|/(p-1)$。在 $P$ 上全部排除零余数，在 $B$ 上再排除 $R_p$。每个 $p\in B$ 实际余下的比例为

$$
1-\frac{1+|R_p|}{p}=(1-1/p)(1-\delta_p).
$$

[DeficitDensity.exact_density](GoldbachDeficitDensity.lean) 逐项提取零余数的代价。如果

$$
\sum_{p\in B}\delta_p\log p\le 5\log t,
$$

则 [DeficitMass.expense](GoldbachDeficitMass.lean) 和 [DeficitDensity.level_cost](GoldbachDeficitDensity.lean) 保证可以使用上一版的[行内乘积筛](GoldbachProductLimit.lean)，截断参数为 $t^{16}$。这里利用了不超过 $t$ 的素数的欧拉乘积至少为 $L/1024$，去掉整除 $m$ 的素数所损失的因子至多为 $m/\varphi(m)$。

对同一行中 $U\setminus E$ 的元素计数。它们没有不超过 $t^{16}$ 的素因子。若这部分非空，可在其中选一点作为行的代表。[DeficitRow.row_bound](GoldbachDeficitRow.lean) 给出避开 $B$ 上指定余数的元素数上界

$$
\frac{d_C V}{\varphi(m)}\prod_{p\in B}(1-\delta_p)+\frac{e_C\epsilon}{m}.
\tag{4}
$$

例外集 $E$ 包括[乘积筛的例外点](GoldbachProductException.lean)、区间 $[1,t^{16}]$ 和新增数中落在较宽半素数区间以外的部分。三部分大小分别至多为 $\epsilon,2\epsilon,2\epsilon$。完整证明见 [DeficitClean.size 和 rough](GoldbachDeficitClean.lean)。

### 3.2 给每次命中一个权重

允许为每个 $p\in B$ 选择实数 $a_p\ge0$，以概率 $1-e^{-a_p}$ 独立启用该素数的排除表。给定元素 $n$，它通过全部已启用表的概率是 $e^{-f(n)}$，其中

$$
f(n)=\sum_{p\in B}a_p\,\mathbf 1_{n\bmod p\in R_p}.
$$

[DeficitAverage.point 和 moment](GoldbachDeficitAverage.lean) 通过对全部子集作有限求和证明这个等式，并控制式 (4) 主项的平均值。各项相乘后，用 $1-x\le e^{-x}$ 即得

$$
\sum_{n\in U} e^{-f(n)}
\le \frac{d_C V}{\varphi(m)}
   \exp\!\left(-\sum_{p\in B}(1-e^{-a_p})\delta_p\right)
   +\frac{e_C\epsilon}{m}+|U\cap E| .
\tag{5}
$$

[DeficitDual.main](GoldbachDeficitDual.lean) 先处理去掉例外点的集合，[DeficitFull.extend](GoldbachDeficitFull.lean) 再把这些点加回去。这一平均对同一个 $n$ 的多次命中保留了重数。

### 3.3 人数门槛产生指数节省

选择 $R_p=R_p(U)$。设 $M=M_m(U)$，$M_0=\min(M,4\ell)$。每个 $\delta_p$ 都在 $[0,1]$，故存在一组素数 $B$，使得

$$
M_0\le M'=\sum_{p\in B}\delta_p\le M_0+1.
$$

如果 $M\le4\ell$ 可取全部素数。否则逐项增加，直到首次达到 $4\ell$。因 $p\le Z$，有 $M'\log Z\le5\log t$。[DeficitBudget.trim 和 cost](GoldbachDeficitBudget.lean) 验证了这个选择和代价上限。

令 $a_p=1$。按余数分别计数可知 $\sum_{n\in U}f(n)\le |U|M'/4$。由指数函数的切线不等式，

$$
|U|e^{-M'/4}\le\sum_{n\in U}e^{-f(n)}.
$$

[DeficitLower.counting 和 tangent](GoldbachDeficitLower.lean) 的证明也包含空集合的情形。代入式 (5) 并用 $1-e^{-1}\ge1/2$。两边乘以 $e^{M'/2}$，注意

$$
e^{M'/4}\ge Q_m(U),\qquad e^{M'/2}\le 2LQ_m(U).
$$

得到 [DeficitMoment.row](GoldbachDeficitMoment.lean) 的上界。除以 $Q_m(U)$ 后，再用 $\varphi(m)\le m$、$Q_m(U)\le L$、$L^2\epsilon\le V$，即得式 (1)。

## 4. 对共同覆盖的推论

假设 $|S|>K_{C,b}F$。根据[前一阶段的损失界](GoldbachPeelReduction.lean)，两列稳定后的大小都超过 $(c_C+12)F$。记 $X_1=S_\infty$，$X_2=T_\infty$。取

$$
R_p=R_p(X_1)\cup R_p(X_2).
$$

由式 (3) 的 $m=1$ 情形，[DeficitPair.union_bound](GoldbachDeficitPair.lean) 给出

$$
\sum_{p\le Z}\frac{|R_p|}{p-1}<2T=8\log(L/\ell).
\tag{6}
$$

两列逐轮递减，因此在 $R_p$ 之外，对每个 $1\le r<p$ 和任意两轮 $i,j$，有

$$
c_p(S_i,r)>\frac{|X_1|}{4(p-1)},\qquad
c_p(T_j,r)>\frac{|X_2|}{4(p-1)}.
$$

分母相同，两侧分子分别取各自稳定列的长度。在不同轮次上共用这组例外，计数门槛也不随轮数改变。

**按例外比例估计。** 对任意 $\eta>0$，需要至少 $\eta(p-1)$ 个例外余数的素数少于 $8\log(L/\ell)/\eta$ 个。取 $\eta=0.01$ 时，除了少于 $800\log(L/\ell)$ 个素数外，两列均在超过 99% 的非零余数类中达到上面的人数下界。

**按例外个数估计。** 取充分大的整数 $z\le Z$。记 $\pi(z)$ 为不超过 $z$ 的素数个数。由式 (6) 以及 $\sum_{p\le z}\log p\ge z/2$ 得

$$
\sum_{p\le z}|R_p|<8\ell z\le16\ell\log(z)\,\pi(z)
\le \frac{L}{64}\pi(z).
\tag{7}
$$

最后一步用了 $z\le Z$。因此，$|R_p|\ge4L$ 的素数少于 $\pi(z)/256$ 个。[DeficitMean.sum](GoldbachDeficitMean.lean) 和 [DeficitFrequency.all_prefixes](GoldbachDeficitFrequency.lean) 证明存在一个固定起点 $z_0$，对充分大的 $N$ 和所有 $z_0\le z\le Z$，式 (7) 同时成立。这里求和覆盖从 2 开始的全部素数，没有断言任意短区间也有此界。

**在两列中独立选组。** [DeficitStable.paired](GoldbachDeficitStable.lean) 对任意两个允许的模数 $m,l$ 成立。用它们分别对左、右稳定列分组。两列各去掉至多 $(c_C+12)F$ 个元素后，任取左、右各一个剩余元素，考察它们在原稳定列所属的两个组。对所有 $p\le Z$ 且 $p\nmid ml$ 的素数，用这两组代替 $X_1,X_2$，式 (6) 和按比例的结论仍成立。比较其他轮次时，仍然取这两个给定的同余类。例外素数和例外余数可以依赖于所选组对。

第 21 版在较大的素数范围内证明了许多素数上至多有一个例外。本版在较小范围内控制了全部例外余数的总量，并把人数门槛提高到与实际稳定列长度成比例。两个结论可以同时使用。

## 5. 不同模数和重叠分组的判据

取有限多个集合 $U_i$，各自是 $D$ 或 $A$ 的子集。第 $i$ 个集合全部位于某个允许模数 $m_i$ 的一个余数类内，允许各组重叠。给各组非负权重 $w_i$。写

$$
H(n)=\sum_{i:n\in U_i}w_i,\qquad
P=\sum_i\frac{w_i}{\varphi(m_i) Q_{m_i}(U_i)}.
$$

将式 (1) 乘以 $w_i$ 求和，例外项恰好是 $2L\sum_{n\in E}H(n)$。[DeficitFamily.family](GoldbachDeficitFamily.lean) 因而证明，若 $H(n)\le H$ 对每个例外元素都成立，则

$$
\sum_i w_i|U_i|\le c_C V P + 10L\epsilon H .
$$

若 $H(n)\le\ell^2$ 对每个元素都成立，且 $P\le\ell/L$，右端至多为 $(c_C+10)F$。[DeficitCertificate.cover 和 sharp](GoldbachDeficitCertificate.lean) 给出两种直接用法。

1. 若 $H(n)\ge1$ 对目标集合的每个元素都成立，则目标集合的大小至多为 $(c_C+10)F$。
2. 若各组都取自同一个 $U$，且 $2\sum_i w_i|U_i|\ge |U|$，则 $|U|\le2(c_C+10)F$。这里按权重和重数计算，允许某些元素没被覆盖。

例如只用模数 1 和组 $U$，权重为 1。只要 $M_1(U)\ge4\log(L/\ell)$，这组的代价就不超过 $\ell/L$。允许不同模数后，可以利用只在部分同余类中出现的偏差。

## 6. 仍待证明的命题

[DeficitAlternative.rounds](GoldbachDeficitAlternative.lean) 表明，若 $|S|>K_{C,b}F$，则每一轮的每一列 $U$ 都有 $M_1(U)<4\log(L/\ell)$，且不存在满足第 5 节第二种用法的分组和权重。定义包含任意有限组数、不同模数和可能重叠的组。

记 $u(Y)$ 为从左列 $Y\subseteq D$ 开始、右列仍从 $T_0$ 开始筛选后，稳定时两列长度的较小值。若 $u(Y)>2K_{C,b}F$，则对每个 $S\subseteq Y$ 且 $2|S|\ge|Y|$，重新从 $S$ 开始也有上述限制和共同余数结论。理由是 $u(Y)\le |Y|\le2|S|$。

[DeficitRemaining.exact_remaining](GoldbachDeficitRemaining.lean) 将这些限制与[上一版的条件](GoldbachProductRemaining.lean)合并，并证明新剩余命题与原题等价。仍须在所有剩余条件都成立时证明 $u(Y)\ll_C F$（固定辅助参数）。尤其当各组的余数计数接近均分时，$Q_m$ 可能很接近 1，式 (1) 仍只给出 $V$ 量级的主项。一般上界与目标之间的因子 $L/\ell$ 尚未消去。U4 和强哥德巴赫猜想均未由本版解决。

## 7. 复核

独立的[有限检查](audit_deficits.py)使用小集合枚举组合恒等式和边界情况，指数值比较允许浮点误差。上述渐近结论由 Lean 证明。[有限检查结果](deficits-checks.json)如下。

| 项目 | 覆盖范围 |
| --- | --- |
| 排除表平均 | 4,096 张表，196,608 次逐点核对，32,768 次密度核对 |
| 分组与人数门槛 | 4,096 个子集和 8 个模数，147,456 个组，199 个非空类恰好位于门槛上 |
| 两列共同例外 | 65,536 对集合，74,133 次扩大集合后的计数检查，393,216 次比例检查 |
| 分组重叠 | 2,187 组权重，10,935 次例外项核对 |

在解压后的源码目录中，使用 Python 3.11 或更新版本运行

~~~bash
sha256sum -c deficits-SHA256SUMS
python3 -B audit_deficits.py
~~~

完整复核使用 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已安装依赖的 [Lake 项目根目录](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08448dac710a863aaefa784b2b31b7838b6d70f4/lean) 中运行下列命令，路径换成实际解压路径。

~~~bash
python3 -B /path/to/Goldbach-Deficits/verify_deficits.py --kernel
~~~

[验证脚本](verify_deficits.py) 从源码顺序编译 196 个模块，核对 [1,265 条定理声明的公理依赖](deficits-axioms.txt)，并对 23 个新增模块做独立内核回放。本版新增 73 条定理声明，包含辅助引理。公理依赖只有 `propext`、`Classical.choice` 和 `Quot.sound`。[编译记录](deficits-verification.txt) · [内核回放](deficits-kernel.txt) · [校验清单](deficits-SHA256SUMS)

2026 年 12 月 31 日核对时，Goldbach.tech 上的 U4 为 `open`。官方命令行返回的题面表达式与本地 `SemiprimeReduction.Published` 逐字相同，SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。全部 196 个模块通过了官方命令行的本地辅助源码检查。没有向官网提交完整题解。
