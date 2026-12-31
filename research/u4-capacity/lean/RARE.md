# U4 第二十四版 · 连续偶数上的删除限制与稀疏例外

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [连续区间归约](GoldbachRareRun.lean) · [逐点估计](GoldbachRareShift.lean) · [稀疏性](GoldbachRareCount.lean) · [复核脚本](verify_rare.py) · [第二十三版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/1a4b057a51893709acc1cae76f8b367492f9da57/research/u4-capacity/lean/BALANCE.md)

**U4 仍开放。** 本版给出两种互补的结论。对每个允许替换的充分大偶数，一整段相邻偶数可以共同限制删除集和新增集。另一方面，允许任何合格替换的偶数，在 $[1,X]$ 中只有 $o(X/(\log X)^k)$ 个，对每个固定的自然数 $k$ 都成立。后一条使用已公开的二元哥德巴赫平均误差定理。

| 想核对的结论 | Lean 入口 | 是否需要另取社区源码 |
| --- | --- | --- |
| 哪些元素可以按题目要求的规模控制 | [RareRun.bound、exact_run](GoldbachRareRun.lean) | 否 |
| 怎样把多个目标的计数合并 | [RareCover.fractional、exact_cover](GoldbachRareCover.lean) | 否 |
| 替换前后有序表示数的变化 | [RareStable.stable、uniform](GoldbachRareStable.lean) | 否 |
| 同一名单对所有替换都适用 | [RareShared.shared](GoldbachRareShared.lean) | 否 |
| 名单有多小，允许替换的目标有多稀疏 | [RareSparse.all_exponents](GoldbachRareSparse.lean)、[RareCount.density_zero](GoldbachRareCount.lean) | 是 |
| 结合上版约束后的剩余问题 | [RareRemaining.exact_remaining](GoldbachRareRemaining.lean) | 是 |

## 1. 题目与尚缺的一步

固定 $C\ge0$。令 $N$ 为充分大的偶数，从小于 $N$ 的全部素数 $P_N$ 中删掉 $D$，补入同样多个属于 $[2,N)$ 的合数 $A$。新集合 $S=(P_N\setminus D)\cup A$ 不允许有 $x+y=N$，包括 $x=y$。对每个 $1\le q\le \sqrt N$ 及每个模 $q$ 的狄利克雷特征 $\chi$，还要求

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le\sqrt N(\log N)^C .
$$

下文称这样的 $(D,A)$ 为合格替换。记

$$
L=\log N,\qquad \ell=\log L,\qquad F=\frac{N\ell^2}{L^3},\qquad
G=\frac{N\ell}{L^3},\qquad \varepsilon=\frac{N}{L^4},\qquad
z=\left\lfloor\exp(L/512)\right\rfloor^{16}.
$$

[官网命题的逐字副本](GoldbachCertificates.lean) 是 `SemiprimeReduction.Published`。它要求对**每个**充分大的偶数和**每一组**合格替换证明 $|D|\ll_C F$。已有一般上界为 $O_C(N\ell/L^2)$，仍相差因子 $L/\ell$。下文没有给出起点的数值。

## 2. 逐点结论与连续区间

对正偶数 $y$ 以及任一列的子集 $U\subseteq D$ 或 $U\subseteq A$，令 $T_y(U)$ 包含满足下列任一条件的 $x\in U$。

- $y-x$ 为素数。
- $y-x\in A$。
- $x<y$，且没有素数 $p\le z$ 整除 $y-x$。

当 $x\ge y$ 时这三条都不成立。设 $\rho(y)=y/\varphi(y)$，$c_C=6\cdot2097152\,(2(C+264)+12)$。[RareShift.estimate](GoldbachRareShift.lean) 证明，对充分大的 $N$ 同时有

$$
|T_y(U)|\le c_C\,G\,\rho(y)+21\varepsilon .
$$

这里对正偶数 $y$ 没有上界。取 $1\le y\le N$ 时，$\rho(y)\le40\ell$，故右侧为 $O_C(F)$。

**把一段连续偶数一起处理。** 取 $Y_N$ 为 $[N,N+\lfloor\ell\rfloor]$ 内的所有偶数。对 $U=D$ 或 $A$，令

$$
B(U)=\{x\in U:\ \forall y\in Y_N,\quad y-x\text{ 非素数},\quad
 y-x\notin A,\quad \exists p\le z\text{ 为素数且 }p\mid y-x\}.
$$

不同 $y$ 的小素因子可以不同。这里 $x<N\le y$，所以每个补数都是正数。[RareRun.bound](GoldbachRareRun.lean) 给出

$$
|U|\le |B(U)|+(c_C+21)(72+16M)F,\qquad
M=\sum_{n=1}^\infty\frac{\log n}{n^2}.
$$

结论对任意一列的子集也适用。[RareRun.exact_run](GoldbachRareRun.lean) 进一步证明以下等价式。

> U4 成立，当且仅当对每个固定的 $C$，每组充分大偶数上的合格替换都能在 $D$ 和 $A$ 中选出一列 $U$，使 $|B(U)|\ll_C F$。选择哪一列可以依赖于替换。

这用到了 $|D|=|A|$。尚缺 `RareRun.Residual` 本身的证明。即使每个位置都有小素因子，也还没有得到所有这些限制交集的规模上界。

### 为什么一整段只付一次误差

在[短区间估计](GoldbachRareWindow.lean)中，若 $Y\subseteq[a,a+H)\cap[1,N^2]$，则

$$
\sum_{y\in Y}\rho(y)\le(24+8M)H+24\ell .
$$

具体地，$\rho(y)\le 8+8\sum_{p\mid y}(\log p)/p$。大于 $L$ 的素因子对内和贡献至多 $\log(y)/L\le2$。其余素数每个至多整除 $H/p+1$ 个目标，交换求和后得到 $HM+3\ell$ 的界。代入 $H=\lfloor\ell\rfloor+1\le2\ell$ 即得所需的总成本。

[加权版本](GoldbachRareCover.lean)允许取任意有限正偶数集 $Y$ 与非负权重 $w_y$，只需 $\sum_{y\in Y}w_y\rho(y)\le J\ell$。对每个 $x$ 累加所有使 $x\in T_y(U)$ 的权重。累计至少为 1 的元素至多有 $(c_C+21)JF$ 个。对 $Y_N$ 取单位权重即得上述结论。

### 单个目标的估计从何而来

[FreeSieve.capacity](GoldbachFreeSieve.lean) 取分组模数 1。逐个小素数排除余数 $0,y$，两者仅在 $p\mid y$ 时相同。模 2 处相同，满足筛权要求。重复余数产生的欧拉乘积至多为 $\rho(y)$。[DeficitClean](GoldbachDeficitClean.lean) 给出一个两列共用的例外集，大小至多 $5\varepsilon$。排除 $x$ 或 $y-x$ 落入这个集合的情况后，符合条件的元素通过筛选。两侧合计至多 $10\varepsilon$，再加原筛法的 $11\varepsilon$。

令 $R(y)$ 为素数有序对 $p+q=y$ 的个数，对角线算一次。以 $R_S(y)$ 表示用 $S$ 中的元素相加的有序表示数。[RareStable.stable](GoldbachRareStable.lean) 证明对每个正偶数 $y\le N$ 都有

$$
|R_S(y)-R(y)|\le 2(c_C\,G\,\rho(y)+21\varepsilon).
$$

丢失的表示至少一端属于 $D$，新增的表示至少一端属于 $A$。两类分别计数，以仍保留的素数对为共同基准。$y=N$ 时新集合的表示数为零，所以这也给出 $R(N)$ 的上界。单凭 $R(N)$ 较少无法控制所有被删素数。

## 3. 同一份稀疏例外名单

对整数 $X\ge1$ 定义

$$
E(X)=\{1\le y\le X:\ y\text{ 为偶数且 }R(y)(\log y)^2\le y/8\}.
$$

它由普通素数对决定，与 $D,A,C$ 都无关。每个固定的 $C$ 有自己的充分大起点。

1. [RareCut.restriction](GoldbachRareCut.lean) 给出必要条件。若 $N$ 足够大且存在合格替换，则 $N\in E(N)$。
2. [RareShared.shared](GoldbachRareShared.lean) 证明，$[N/2,N]$ 内每个不在 $E(N)$ 的偶数 $y$，经过**任意一组合格替换**后，仍保留超过 $N/(32L^2)$ 组有序素数对。原本至少有 $R(y)>N/(16L^2)$ 组，而丢失的组数至多 $O_C(F)=o(N/L^2)$。保留下来的是原素数对，允许不同替换保留不同的对。
3. [RareSparse.all_exponents](GoldbachRareSparse.lean) 证明对每个固定的自然数 $k$，当 $X$ 足够大时，$|E(X)|\le X/(\log X)^k$。[RareNearby.union_bound](GoldbachRareNearby.lean) 把同样的界用于所有合格替换的例外目标之并。
4. 设 $Q_C(X)$ 为 $1$ 至 $X$ 中允许存在合格替换的偶数个数。每个偶数计一次，可以使用完全不同的集合。[RareCount.density_zero](GoldbachRareCount.lean) 给出
$$
\lim_{X\to\infty}\frac{Q_C(X)(\log X)^k}{X}=0 .
$$

即使对每个固定的 $k$ 都成立，仍允许无穷多个例外。第 2 节的逐点命题在每个这种例外上都需要证明。[RareRemaining.exact_remaining](GoldbachRareRemaining.lean) 在保留[上版剩余条件](GoldbachBalanceRemaining.lean)的同时，加入了目标在名单内、邻近的不足表示目标全在同一名单内及其数量上界。该文件证明的是等价式。

### 外部定理用在何处

令 $V(n)=\sum_{j=1}^{n-1}\Lambda(j)\Lambda(n-j)$。[RarePowers.upper](GoldbachRarePowers.lean) 给出

$$
V(n)\le R(n)(\log n)^2+2(\psi(n)-\theta(n))\log n .
$$

第二项是 $o(n)$。对名单内充分大的偶数，$V(n)\le n/4$。二元奇异级数 $\mathfrak S(n)$ 在偶数上至少为 1，故主项 $\mathfrak S(n)(n-1)$ 与 $V(n)$ 的差的绝对值至少为 $n/4$。使用社区已经证明的平均误差界

$$
\sum_{1\le n\le X}|V(n)-\mathfrak S(n)(n-1)|\ll_b X^2/(\log X)^b
$$

并在 $X/(\log X)^k$ 处分段，先取 $b=2k$，再增加指数吸收常数。见 [RareMean.savings](GoldbachRareMean.lean) 和 [RareSparse.analytic](GoldbachRareSparse.lean)。没有使用广义黎曼猜想。

具体使用 [GoldbachBinaryMean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b58251873257f04342dfe9662fd8a56c02da9ee0/lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinaryMean.lean) 的 `goldbachBinaryWeighted_mean_isBigO` 及偶数奇异级数下界，并通过 [GoldbachBinaryPrimePowers](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b58251873257f04342dfe9662fd8a56c02da9ee0/lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinaryPrimePowers.lean) 核对加权和的定义。原作者为 lixiang90 和贡献者，Goldbach Proofs 作了适配，相关文件标注 Apache-2.0。此处只附来源与校验值。

## 4. 独立的双线性筛估计

[边数上界](GoldbachRareEdges.lean) 还可以处理任意 $U,V\subseteq[0,N)$。设 $\mathcal P$ 为一组素数，每个都至少为 $Y\ge3$。取整数 $s$ 满足 $s^8\le N$，并要求截断质量至少为 $1/2$。这里截断质量是各素数独立以概率 $1/p$ 选中时，所有选中素数的乘积不超过 $s$ 的概率。那么

$$
\#\{(x,y)\in U\times V:\ \forall p\in\mathcal P,\ x\not\equiv y\pmod p\}
\le 4|U||V|\prod_{p\in\mathcal P}(1-1/p)+72N^2/Y .
$$

[核函数](GoldbachRareKernel.lean) 取各个 $p\,\mathbf 1_{x\equiv y\bmod p}-1$ 的乘积。[平方展开](GoldbachRareExpansion.lean)只出现乘积至多为 $s^2$ 的素数子集。常数项由上式的乘积控制，其他系数绝对值至多 $3/Y$。再用[二次型](GoldbachRareQuadratic.lean)和[极化恒等式](GoldbachRareMix.lean)控制总误差。

[应用](GoldbachRareTail.lean)取 $Y=L^{k+4}$，素数上限为 $\lfloor\exp(L/512)\rfloor$。对任意一列的子集，除至多 $N/L^k$ 个平移外，通过这些素数筛选的元素只有 $O_{C,k}(F)$ 个。这项估计对更一般的差集成立。第 2 节利用了更具体的检验条件，因此可以逐点控制素数补数。

## 5. 复核与提交状态

在解压目录或该目录的本地副本中快速检查。

~~~bash
sha256sum -c rare-SHA256SUMS
python3 -B audit_rare.py
~~~

[独立脚本](audit_rare.py) 用整数和有理数核对小规模恒等式。[结果](rare-checks.json) 包括 15,709 组等大替换、135,388 次有序表示计数检查、7,596 次覆盖检查、16,120 次短区间检查和 18,431 次筛权平方检查。有限算例没有检验所有狄利克雷特征，不用于证明渐近结论。

完整复核使用 Lean 4.36.0、Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 和支持严格 zip 的 Python 3.10 或更新版本。在已安装依赖的 [Lake 项目根目录](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/b58251873257f04342dfe9662fd8a56c02da9ee0/lean) 执行下列命令之一，按实际位置修改脚本路径。`--kernel` 额外回放所选范围内的新增模块。

~~~bash
python3 -B /path/to/Goldbach-Rare/verify_rare.py --pointwise --kernel
python3 -B /path/to/Goldbach-Rare/verify_rare.py --fetch --kernel
python3 -B /path/to/Goldbach-Rare/verify_rare.py --sources /path/to/goldbach-proofs/lean --kernel
~~~

- 第一条只编译逐点部分和它的依赖，共 247 个本地模块、1,471 条定理声明。入口为 `GoldbachRareRun`。无需另取社区模块。
- 后两条均复核全部 251 个本地模块、1,481 条定理声明。前者用 curl 下载固定版本，后者从本地读取。都会根据[清单](rare-imports.json)校验并从源码编译另需的 46 个社区模块。
- 本轮新增 24 个模块、95 条定理声明，含辅助引理。实际检查复用了上一版 227 个模块的编译产物，其构建输入及[上一版清单](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/1a4b057a51893709acc1cae76f8b367492f9da57/research/u4-capacity/lean/balance-SHA256SUMS)均逐项核对。本轮从源码编译 24 个新增模块及 46 个社区模块，逐条检查两套图的公理依赖，并回放全部 24 个新增模块。仅出现 `propext`、`Classical.choice`、`Quot.sound`。
- [编译核验记录](rare-verification.txt) · [逐条公理](rare-axioms.txt) · [内核回放](rare-kernel.txt) · [校验清单](rare-SHA256SUMS)

2026 年 12 月 31 日 UTC，官方 CLI 将 U4 标为 `open`，题面 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。本地 251 个辅助文件通过 CLI 源码检查，未执行完整题解目标检验。平台返回 `cuts_closed`，且题目说明规定社区导入连同传递依赖最多 32 个。带平均误差定理的版本共需 46 个，超出这一限制。逐点版本避开了这些依赖，仍待证明 `RareRun.Residual`。本次未向官网提交 U4 完整题解，也没有证明强哥德巴赫猜想。
