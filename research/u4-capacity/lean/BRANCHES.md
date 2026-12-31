# U4 第十九版 · 两层余数覆盖与重复配对

[Goldbach.tech 题面](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [第十八版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/f085e0e07120bda14a8f01014153dc1785e803f3/research/u4-capacity/lean/FILTERS.md) · [两层覆盖](GoldbachBranchTree.lean) · [例外总量](GoldbachMassRows.lean) · [配对](GoldbachBranchPacking.lean) · [剩余命题](GoldbachBranchRemaining.lean)

**U4 仍开放。** 上一版找到了许多素数 $p$，使每个非零余数类都有大量被删素数。这一版固定其中任意一类，继续按另一个素数 $q$ 分组。若删除集足够大，第二次分组也必须广泛覆盖非零余数。我们还证明，这些双重同余类里有大量被删素数可以反复配到不同的新增半素数。

两条覆盖结论的量词不同。第一条保证选出的 $p$ 的**每个**非零余数类都有第二层选择。第二条对**每个**小素数 $p$ 都适用，允许少数元素所在的类例外，换来更多、更大的第二层素数，还能要求它们都不整除 $N$。

## 1. 问题和记号

固定 $C\ge0$，令 $N$ 为充分大的偶数。从小于 $N$ 的素数中删除集合 $D$，加入同样多的合数 $A\subseteq[2,N)$。新集合中没有两个元素的和等于 $N$，两个元素允许相同。对每个 $1\le m\le\sqrt N$ 及每个模 $m$ 的狄利克雷特征 $\chi$，假设

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|
\le\sqrt N(\log N)^C .
$$

称之为合格替换。下文使用自然对数，记

$$
L=\log N,\quad \ell=\log L,\quad F=\frac{N\ell^2}{L^3},\quad
G=\frac{N\ell}{L^3},\quad \varepsilon=\frac{N}{L^4},
$$

$$
X=\lfloor N^{1/16}\rfloor,\quad t=\lfloor N^{1/512}\rfloor,\quad z=t^{16},
\quad c_C=6\cdot2097152\cdot(2(C+264)+12).
$$

U4 的目标是证明 $|D|\ll_C F$。记 $S_{p,y}$ 为 $S$ 中模 $p$ 等于 $y$ 的元素，$S_{p,y;q,u}$ 为再加上模 $q$ 等于 $u$ 的元素。以下两个次数下界分别用于第一层和第二层。

$$
w(p)=\frac{G}{p-1}+\frac{F\log p}{Lp},\qquad
h(p,q)=\frac{N}{L^3(p-1)(q-1)} .
$$

## 2. 每个非零余数类都有第二层选择

给定合格替换，可在观察任何子集之前选出 $V\subseteq D$ 和第 4 节的整套配对，满足 $|D\setminus V|\le26F$，且 $V$ 中所有元素都没有不超过 $z$ 的素因子。

任取 $U\subseteq D$，令 $S=U\cap V$。给定非负整数 $k,b$，设

$$
A_C(k,b)=c_C(72+24k+2^{b+3})+876 .
$$

[BranchPacking.supply 和 large](GoldbachBranchPacking.lean) 证明，若 $|U|>A_C(k,b)F$，就有超过 $L^k$ 个素数 $p$ 同时满足

1. $L^{k+1}<p\le t$ 且 $p\nmid N$。
2. 对每个非零余数 $y\bmod p$，都有 $|S_{p,y}|>w(p)$。
3. 对每个这样的 $y$，都有超过 $b$ 个不同的奇素数 $q\le t$，满足 $q\ne p$，且对一切非零余数 $u\bmod q$ 都有

$$
|S_{p,y;q,u}|>h(p,q).
$$

这里 $q$ 可以依赖 $p,y$，第 3 条允许 $q\mid N$。例如取 $k=1,b=2$，在相应大小条件下就有超过 $\log N$ 个第一层素数，每个非零余数类都能继续选至少三个第二层素数。没有要求这些选择在不同的类之间相同。

## 3. 按元素计的例外总量

记 $B_C(k)=c_C(104+24k)+445$。设 $S\subseteq D$ 或 $S\subseteq A$，其中每个元素都没有不超过 $z$ 的素因子。固定任意 $1\le m\le X^3$。在每个与 $m$ 互素的余数 $r\bmod m$ 下，收集满足以下条件的素数 $q$，组成 $Q_r$。

$$
L^{k+1}<q\le t,\qquad q\nmid mN,\qquad
|S_{m,r;q,u}|>\frac{w(q)}{\varphi(m)}
\quad\text{对每个非零余数 }u\bmod q.
$$

[MassRows.exceptional](GoldbachMassRows.lean) 给出了所有选择不足的类中**元素个数之和**的上界

$$
\sum_{\substack{0\le r<m,\ \gcd(r,m)=1\\ |Q_r|\le L^k}}
|S_{m,r}|\ \le B_C(k)F .
$$

因此，若对某个 $m$，这些类已经包含了 $S$ 中至少一半的元素，就可直接推出 $|S|\le 2B_C(k)F$。对不同的 $m$，例外集合可以不同。

特别地，取任一素数 $p\le t$，所有元素都落在与 $p$ 互素的类中。只要 $|S|>2B_C(k)F$，超过一半的元素所在的类就分别拥有超过 $L^k$ 个符合条件的 $q$。此时 $w(q)/(p-1)\ge h(p,q)$，所以[这些类也满足第 4 节配对结论的次数条件](GoldbachMassCells.lean)。这里的“一半”按元素个数计算，各余数类的大小可以不同。

证明中，对每个未达标的 $q$ 只需从当前类中移去一个出现次数偏低的非零余数类。由 $\sum_{q\le N,\ q\text{ 素}}w(q)\le5F$，每个起始类的损失至多为 $5F/\varphi(m)$。对剩余集合，能覆盖全部非零余数的素数只可能来自小素数、$mN$ 的素因子和 $Q_r$。当 $|Q_r|\le L^k$ 时，[MassWindow.cheap](GoldbachMassWindow.lean) 将相应欧拉乘积限制在 $(104+24k)\ell$。最后利用[第十八版的逐类估计](GoldbachFreeInverse.lean)和至多 $\varphi(m)$ 个互素余数类求和。该步骤避免了将最大误差乘以类数。

## 4. 同一批被删素数的重复配对

[SparseRounds.simultaneous](GoldbachSparseRounds.lean) 给出一个公共集合 $W\subseteq D$，满足 $|D\setminus W|\le24\varepsilon$。对以下全部轮次 $(m,i)$，每个 $d\in W$ 都配到一个 $a=f_{m,i}(d)\in A$，且 $a\equiv d\pmod m$。

| 模数 | 轮次编号 | 总轮数 |
| --- | --- | --- |
| $1\le m\le X^4$ | $i=0$ | $X^4$ |
| $1\le m\le X^2$ | $1\le i\le X^3$ | $X^5$ |

每轮中不同的 $d$ 配到不同的 $a$。固定一个 $d$，跨全部 $X^4+X^5$ 轮也不会重复使用同一伙伴。不同轮次允许同一个 $a$ 配给不同的 $d$。这里使用整个新增集合 $A$。[第十七版](GoldbachRootPacking.lean) 在更大的模数范围内给出另一套配对，允许每轮有不同的例外。

[单轮构造](GoldbachSparseMatch.lean)允许每个 $d$ 禁用至多 $K$ 个伙伴。先找极大匹配。一个类若还有未配的 $d$，类内所有未配的 $a$ 都必须在它的禁用表上。结合特征和估计，每轮损失至多为

$$
4\sqrt m\,\sqrt N L^C + mK .
$$

[逐轮构造](GoldbachSparseFamily.lean)禁用已经用过的伙伴，取 $K=2X^5$。最后一次移去各轮未配元素的并集。

进一步从 $W$ 去掉小素数和[不满足局部例外上界的元素](GoldbachSparseBalanced.lean)，得到第 2 节的 $V$。称半素数 $a=rs$ 符合要求，若 $r,s$ 为素数，允许相同，且

$$
\frac{\sqrt N}{L^{C+74}} < r\le s < \sqrt N L^{C+74}.
$$

对 $S\subseteq V$，固定两个不同的素数 $p,q\le t$，取 $T=S_{p,y;q,u}$，且 $|T|>h(p,q)$。在模 $pq$ 的每个 $1\le i\le X^3$ 的轮次里，$T$ 中配不到上述半素数的元素至多有 $h(p,q)/4$ 个。对元素与轮次两次计数，[SparseCells.plenty](GoldbachSparseCells.lean) 得出

$$
\#\{d\in T\mid d\text{ 在至少 }X^3/2\text{ 轮中配到符合要求的半素数}\}
>\tfrac12|T| .
$$

这些伙伴对同一个 $d$ 两两不同。所用的 $V$ 和全部配对在选取 $S,p,y,q,u$ 之前已经确定。不同的双重同余类里，满足这一半数条件的元素可以不同。

## 5. 如何让第一层每个余数类都能继续分组

[RowSieve.simultaneous](GoldbachRowSieve.lean) 把误差分配给不同模数。固定 $S\subseteq D$ 或 $S\subseteq A$。对每个 $1\le m\le X^2$，可在任意余数类 $n=r+mi$ 中对 $i$ 使用[两个禁用余数的筛法](GoldbachFreeTarget.lean)。在每个素数 $s\le z$ 处选择两个禁用余数，允许重合，在 $s=2$ 时要求重合。令 $B$ 是不超过 $t$ 且两个禁用余数重合的素数集合。记 $E(B)=\prod_{s\in B}s/(s-1)$。存在非负数 $e_m$，同时对所有 $r$ 及所有这些选择有

$$
\#\{\text{该类中通过筛选的元素}\}\le\frac{c_C G E(B)}{m}+e_m,
\qquad \sum_{m\le X^2}e_m\le10\varepsilon .
$$

每个模数只选一类求和。即使按数据选出最差的一类，这个误差总和仍然成立。[RowIncidence.square](GoldbachRowIncidence.lean) 的关键是任取各模数下的一类，记 $a(n)$ 为 $n$ 命中的类数，则

$$
\sum_{0\le n<N}a(n)^2\le 2N(1+L)^4 .
$$

两个类的交若非空，就落在模最小公倍数的同一类内。固定最小公倍数 $d$，模数对至多有 $\tau(d)^2$ 个。结合[例外元素的重数](GoldbachRowRare.lean)和[筛权平方和](GoldbachRowSquares.lean)，[柯西不等式](GoldbachRowBridge.lean)将例外元素的加权贡献压到 $\varepsilon$ 以内。

对任意 $I\subseteq[1,X^2]$，每个 $m\in I$ 选一类及其中没有小素因子的任意子集 $T_m$。令 $B_m$ 由不超过 $t$ 的素数 $s$ 中满足 $s=2$、$s\mid m$ 或 $T_m$ 覆盖全部非零模 $s$ 余数之一的素数组成。[RowUniform.cumulative](GoldbachRowUniform.lean) 证明

$$
\sum_{m\in I}|T_m|
\le c_C G\sum_{m\in I}\frac{E(B_m)}{\varphi(m)}+400\ell\varepsilon .
$$

重叠按重数计算。应用到第 2 节时，对每个不能继续分组的第一层素数，选一个不合要求的类。[BranchPrune.choose_row](GoldbachBranchPrune.lean) 移去各个第二层素数下出现次数不足的一个类，总代价至多 $4F$，剩余欧拉乘积至多为 $2^{b+2}$。用上式控制这些类的总大小，去掉其并集后再用[第十八版定理](GoldbachFreeRich.lean)选第一层素数，得到[两层结论](GoldbachBranchTree.lean)。

另一项应用允许每个奇素数 $p\le t$ 标记一个非零余数。第一次命中 $p$ 后，可以换成依赖 $p$ 的第二张表，且不能再次用 $p$。初表及每张后续表均可跳过至多 $b$ 个素数。对第 3 节的 $S$，[BranchPrice.enough](GoldbachBranchPrice.lean) 证明除至多 $(3c_C 2^{b+2}+400)F$ 个元素外，余下的元素都至少命中一次，且对命中的每个第一层素数均能继续命中一次。

## 6. 尚待证明的部分

[BranchRemaining.exact_remaining](GoldbachBranchRemaining.lean) 保留[上一版的归约条件](GoldbachFreeRemaining.lean)，再加入本版的共同配对与两层覆盖。设 $Y$ 是原归约经过两次配对筛选后的剩余集合。若

$$
|Y|>2\max\{A_C(k,b),2B_C(k)+26\}F,
$$

则**每个**满足 $2|U|\ge|Y|$ 的 $U\subseteq Y$ 都能在同一 $V$ 和同一套配对上，对 $U\cap V$ 同时应用第 2、3、4 节的结论。

Lean 已证明，固定归约中的合法参数后，控制满足这些附加条件的剩余情形与原题双向等价。仍需证明这些条件同时成立时也有 $|Y|\ll F$，常数可依赖固定参数。余数覆盖很均匀、又能提供大量不同伙伴的集合可能满足所有必要条件。目前的一般上界仍为 $O_C(N\ell/L^2)$，与目标相差 $L/\ell$。本版没有解决 U4 或强哥德巴赫猜想。

## 7. 独立复核

2026 年 12 月 31 日从 Goldbach 官方命令行读取的任务状态为开放。[原题表达式](GoldbachCertificates.lean)的 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。114 个源码文件通过命令行的本地辅助文件检查。本检查允许单独验证辅助引理，官网仍需完整原题证明。本次未向官网提交 U4。

在本目录用 Python 3.11 或更新版本运行

~~~bash
sha256sum -c branches-SHA256SUMS
python3 -B audit_branches.py
~~~

[有限检查](audit_branches.py)覆盖 720 种余数选择、875,840 张两层标记表、2,214 组小规模重复配对、1,872 个互素余数类及 132,814 种轮次失配分布。另有一个供需相等的例子，在六轮贪心配对后 120 个元素中有 118 个保留在共同定义域内。[结果记录](branches-checks.json)用于查验有限组合步骤。渐近结论由 Lean 证明。

从源码复核需要 Lean 4.36.0 与 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已安装依赖的 [Lake 项目](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08448dac710a863aaefa784b2b31b7838b6d70f4/lean) 根目录将下述路径换成实际解压路径并运行

~~~bash
python3 -B /path/to/Goldbach-Branches/verify_branches.py --kernel
~~~

[复核脚本](verify_branches.py)按依赖顺序编译 114 个模块，检查 1,012 条定理声明的公理依赖，并对 20 个新增模块运行内核回放。新增 74 条声明，包含辅助引理。本次在同一隔离目录中分两阶段编译原有 94 个模块和新增 20 个模块。[公理清单](branches-axioms.txt)只出现 `propext`、`Classical.choice` 和 `Quot.sound`。

[源码编译记录](branches-verification.txt) · [内核回放记录](branches-kernel.txt) · [文件校验清单](branches-SHA256SUMS)
