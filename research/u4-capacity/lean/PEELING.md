# U4 第二十版 · 两边一起筛，损失只算一次

[Goldbach.tech 题目](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [第十九版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/bc1adca1c39903db2626d48ddbbda84e3dd2325c/research/u4-capacity/lean/BRANCHES.md) · [筛选规则](GoldbachPeelLoop.lean) · [任意轮次的数量界](GoldbachPeelReduction.lean) · [剩余命题](GoldbachPeelRemaining.lean)

**U4 仍开放。** 本版给出一个可重复使用的计数判据。把被删素数和新增半素数排成两列，检查同一个余数类能否在两列中都继续分组。每轮同时去掉不合格的元素，再用剩下的元素重新检查。无论筛多少轮，最初的被删素数个数，至多等于当前较短一列的长度加上一个固定的误差。这个误差已经达到 U4 要求的量级。

这把问题集中到一类集合上。它们经过反复筛选后仍然很大，且两边的每个元素都能同时通过整段素数范围的检查。尚缺的是这种集合本身的上界。

## 1. 原题及记号

固定 $C\ge0$。对充分大的偶数 $N$，从小于 $N$ 的素数中删除 $D$，加入同样多的合数 $A\subseteq[2,N)$。新集合里任意两个元素的和都不能是 $N$，允许两个元素相同。对所有 $1\le m\le\sqrt N$ 及模 $m$ 的每个狄利克雷特征 $\chi$，假设

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|
\le \sqrt N(\log N)^C .
$$

称这样的替换为合格替换。记

$$
L=\log N,\qquad \ell=\log L,\qquad
F=\frac{N\ell^2}{L^3},\qquad G=\frac{N\ell}{L^3},\qquad
\varepsilon=\frac N{L^4},
$$

$$
X=\lfloor N^{1/16}\rfloor,\qquad t=\lfloor N^{1/512}\rfloor,\qquad
z=t^{16},\qquad Y=\exp\!\left(\frac{L}{64\ell}\right).
$$

U4 的目标是对所有合格替换证明 $|D|\ll_C F$。下文的起始素数 $p$ 满足 $p\le Y$，第二层素数 $q$ 满足 $q\le t$。充分大时 $Y\le t$。

## 2. 每一轮做什么

取任意 $S\subseteq D$ 和非负整数 $b$。初始左列为 $S_0=S$。初始右列 $T_0$ 取 $A$ 中所有满足以下条件的半素数 $rs$，其中 $r,s$ 为素数，允许相同。

$$
\sqrt N/L^{C+74}<r\le s<\sqrt N L^{C+74}.
$$

对任一列 $W$，记 $W_{p,n;q,u}$ 为其中模 $p$ 与 $n$ 同余且模 $q$ 与 $u$ 同余的元素。第 $i$ 轮对 $S_i\cup T_i$ 中的每个 $n$ 进行以下检查。

1. 对每个素数 $p\le Y$，查看与 $n$ 模 $p$ 同余的那一组。
2. 统计有多少个奇素数 $q\le t$ 满足 $q\ne p$，且对每个非零余数 $u\bmod q$ 都同时有

$$
|(S_i)_{p,n;q,u}|>h(p,q),\qquad
2|(T_i)_{p,n;q,u}|>h(p,q),\qquad
h(p,q)=\frac{N}{L^3(p-1)(q-1)}.
$$

3. 若对每个 $p$ 都有超过 $b$ 个这样的 $q$，保留 $n$。两列都按本轮开始时的集合判断，再同步更新为 $S_{i+1},T_{i+1}$。

同一行在两列使用同一组 $q$。不同的行可以有不同选择。这里允许 $q\mid N$。取 $b=0$ 时，每个 $p$ 至少要有一个可选的 $q$。[PeelLoop.step](GoldbachPeelLoop.lean) 给出精确定义。

## 3. 主定理

定义

$$
c_C=6\cdot2097152\cdot(2(C+264)+12),\qquad
P_b=\min\{2^{b+2},\,16(1+\log(b+2))\},
$$

$$
K_{C,b}=164+10c_C P_b.
$$

[PeelReduction.any_round](GoldbachPeelReduction.lean) 证明，对上述任意 $S,b$ 及**任意轮数** $i$ 都有

$$
\boxed{\ |S|\le\min\{|S_i|,|T_i|\}+K_{C,b}F\ } .
$$

更具体地，[PeelLoss.all_rounds](GoldbachPeelLoss.lean) 给左列的常数还可以减去 13。若 $S=D$，两列都是从原替换中最多损失常数倍 $F$ 个元素。若 $S$ 只是 $D$ 的一部分，右列的下界以 $|S|$ 为基准。

- 取 $S=D$。只要某轮中任一列至多有 $MF$ 个元素，即有 $|D|\le(M+K_{C,b})F$。若筛空一列，可取 $M=0$。
- 若每轮还在变化，元素总数就严格下降。[PeelFixed.greatest](GoldbachPeelFixed.lean) 证明至多 $|S_0|+|T_0|$ 轮就达到固定点。任何一对能靠自身元素通过全部检查的子集，都包含在这个固定点里。
- 固定 $C,b$ 后，误差和轮数无关。若让 $b$ 随 $N$ 增大，要保留 $K_{C,b}$ 的增长。公式中的常数没有优化。

[PeelRemaining.exact_remaining](GoldbachPeelRemaining.lean) 保留[上一版的分布、配对与覆盖条件](GoldbachBranchRemaining.lean)，将其中最后要求控制的剩余集合换成以该集合为左列开始筛选后，固定点两列长度中的较小值。新剩余命题与官网 U4 双向等价。证明了等价关系后，仍需给固定点的较小一列建立统一上界。

## 4. 为什么很多轮只需一份误差

### 4.1 先在两列共用一张排除表

对每个素数 $p\le Y$，任选一批要排除的余数 $R_p\subseteq\{0,\ldots,p-1\}$。用 $W_R$ 表示 $W$ 中避开整张表的元素。记

$$
\delta_p=|R_p|/p,\qquad
\mu=\sum_{p\le Y}\delta_p,\qquad
H_R=\prod_{p\le Y}(1+2\delta_p)\le e^{2\mu}.
$$

这些和与积只取素数。若 $4\ell\le\mu\le5\ell$，[AvoidScale.small](GoldbachAvoidScale.lean) 证明 $[0,N)$ 内避开整张表的整数至多有 $3\varepsilon$ 个。

证明对任意一组禁用余数递推。加入一个新素数时，从原有计数中减去各个被禁余数的计数。相容的同余条件用中国剩余定理合并。[AvoidSieve.upper](GoldbachAvoidSieve.lean) 在截断深度 $j$ 给出

$$
\#\{0\le n<N\mid n\text{ 避开整张表}\}
\le N e^{-\mu}+H_R(N/2^j+Y^j).
$$

取 $j=\lfloor32\ell\rfloor$。上式对有限区间直接成立，无需把其中各素数的余数当成独立随机变量。

### 4.2 同时控制两边的差

设 $\mu\le5\ell$，令 $D_R,A_R$ 为两边使用同一张表后的集合。对任意 $1\le m\le t^8$ 以及任意余数 $a\bmod m$，[MaskCompare.moves](GoldbachMaskCompare.lean) 给出

$$
\left|\#\{d\in D_R:d\equiv a\bmod m\}-
       \#\{x\in A_R:x\equiv a\bmod m\}\right|
\le \frac{11\varepsilon}{m}.
$$

其中 $m$ 可以与表内素数有公因子。若 $p\mid m$，整个类要么都被 $p$ 排除，要么全部保留。其余情况使用[带符号的拆分](GoldbachMaskSplit.lean)。记 $E=\sqrt N L^C$，在 $mY^j\le\sqrt N$ 时，[MaskError.transfer](GoldbachMaskError.lean) 对差值的绝对值给出上界

$$
H_R\left(\frac{N}{m2^j}+(4E+1)Y^j\right).
$$

[MaskDepth](GoldbachMaskDepth.lean) 和 [MaskTransfer](GoldbachMaskTransfer.lean) 选取 $j=\lfloor21\ell\rfloor$，把两项合并成上面的 $11\varepsilon/m$。这一估计适用于按实际数据选出的表。

### 4.3 选表时强制每个未标记的类都足够大

对任意 $B\ge0$，一个模 $p$ 的类若只剩至多 $B/p$ 个元素，排除它会使 $\mu$ 增加 $1/p$，而损失不超过 $B/p$。[PeelStable.prune](GoldbachPeelStable.lean) 证明对任意 $S\subseteq[0,N)$，可以损失至多 $5\ell B+3\varepsilon$ 个元素，让剩余每个元素在所有 $p\le Y$ 下所在的类都含有超过 $B/p$ 个剩余元素。

当起始集合足够大时，[MaskFull.extract](GoldbachMaskFull.lean) 选取满足预算和累计损失约束、标记数最多的一张表。由第 4.1 节，它的 $\mu$ 必须小于 $4\ell$，还能承担一个新标记的费用。因此任何没有标记的类都必须超过 $B/p$，连空类也不能漏标。这一步保证从右列看到的每个未标记类，在左列里也有足够多的元素。

### 4.4 从人数下界得到第二层选择

[PeelTail.size](GoldbachPeelTail.lean) 和 [PeelUniform.uniform](GoldbachPeelUniform.lean) 先排除一个大小至多 $N/L^5$ 的公共例外集。对全部 $1\le m\le X^2$ 且约数个数 $\tau(m)\le L^{22}$ 的模数，剩余集合在每个余数类中都能使用以下估计。

取类中任意子集 $W$，其中元素都没有不超过 $z$ 的素因子。令 $B_m(W)$ 为不超过 $t$ 的素数中，等于 2、整除 $m$ 或使 $W$ 覆盖全部非零余数的那些素数。写 $E(B)=\prod_{q\in B}q/(q-1)$，则

$$
\varphi(m)|W|\le c_C G E(B_m(W))+10\varepsilon .
$$

这一点用到了[同余类的最大值估计](GoldbachPeriodMax.lean)和[局部筛权的平方和](GoldbachRowSquares.lean)。在公共例外集之外，新增合数中偏离较宽半素数区间的部分，在每个相关余数类中都至多有 $N/(mL^{45})$ 个。[柯西不等式](GoldbachPeelWeighted.lean)将这部分的加权贡献压到 $\varepsilon/m$。

若一行至多有 $b$ 个第二层选择，就可以对每个其余候选素数删掉一个人数未达标的类。删减后，计入上述欧拉乘积的素数至多有 $b+2$ 个。[PeelPrice.product](GoldbachPeelPrice.lean) 对任意至多含 $a$ 个素数的集合 $B$ 证明了

$$
\sum_{q\in B}\frac{\log q}{q}\le2\log a+1,\qquad
E(B)\le16(1+\log a),\qquad a\ge1.
$$

证明把 $1,\ldots,a$ 中每个数的不同素因子的对数相加，换序后按素数统计倍数。配合逐因子上界 2，可用两种估计中较小的 $P_b$。

取 $\beta=2(c_C P_b+12)$，在第 4.3 节使用 $B=\beta G$。[PeelFans.near](GoldbachPeelFans.lean) 和 [MaskStrong.main](GoldbachMaskStrong.lean) 保证，当 $|S|>(31+5\beta)F$ 时，存在一个 $U\subseteq S\cap D_R$，满足 $|S|\le|U|+(31+5\beta)F$。每个未标记的第一层余数类都可以在 $U$ 内找到超过 $b$ 个第二层素数，使第 2 节的左列次数条件成立。

### 4.5 两边为何能一直互相支持

记 $T'=(T_0)_R$，固定上一步的一组 $p,n,q,u$。由第 4.2 节和[半素数例外控制](GoldbachSparseBalanced.lean)，[MaskCells.dense](GoldbachMaskCells.lean) 证明

$$
h(p,q)<|U_{p,n;q,u}|
\le |(D_R)_{p,n;q,u}|
<2|T'_{p,n;q,u}|.
$$

因此 $U$ 和 $(T_0)_R$ 可以只靠彼此的元素通过全部检查。第 4.3 节的未标记类保证同样适用于右列中的每个元素。[PeelLoop.persists](GoldbachPeelLoop.lean) 证明这两个集合能在每一轮中留下来。第 4.2 节取 $m=1$，再扣除不符合半素数区间的少数新增元素，得到第 3 节中右列额外的 $13F$。整个论证只需要选一次表。

## 5. 若要求第二层素数也很大

[MaskStrong.large](GoldbachMaskStrong.lean) 另给出一个带额外限制的版本。对任意非负整数 $k$，令

$$
H_k=2\big(c_C(104+24k)+15\big).
$$

当 $|S|>(31+5\ell H_k)F$ 时，可以在损失至多 $(31+5\ell H_k)F$ 个左列元素后，对所有未标记的第一层类同时得到超过 $L^k$ 个素数 $q$，且 $L^{k+1}<q\le t$、$q\nmid pN$。左列的次数下界还能加强为

$$
\frac{1}{p-1}\left(\frac{G}{q-1}+\frac{F\log q}{Lq}\right).
$$

这项结果多付了一个 $\ell$ 因子。第 3 节的固定参数上界采用允许 $q\mid N$ 的筛选规则。两种结论的参数不能混用。

## 6. 复核及限制

**小规模独立检查。** [Python 脚本](audit_peeling.py) 穷举模 2、3、5 的 1,024 张排除表，核对 24,576 次计数界、86,016 次带符号差值界和 5,120 次单项更新。另用 8 个素数和 8 个半素数构造小模型，起始素数取 5、7，第二层从 3、5、7 中选择，次数门槛取正且小于 1，$b=0$。对全部 65,536 种子集对，迭代结果均等于直接枚举的所有合格子集对的并。完整输入的轮次变化如下。

| 轮次 | 0 | 1 | 2 | 3 | 4，已稳定 |
| --- | --- | --- | --- | --- | --- |
| 左列长度 | 8 | 7 | 6 | 5 | 4 |
| 右列长度 | 8 | 7 | 6 | 5 | 4 |

[检查记录](peeling-checks.json)含具体数字。这个模型检验组合过程，未假设它满足 U4 的全部算术条件。渐近定理由 Lean 证明。

**源码复核。** 在解压目录用 Python 3.11 或更新版本运行

~~~bash
sha256sum -c peeling-SHA256SUMS
python3 -B audit_peeling.py
~~~

完整复核需要 Lean 4.36.0 与 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在安装好依赖的 [Lake 项目](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08448dac710a863aaefa784b2b31b7838b6d70f4/lean) 根目录，将路径换成实际解压路径后运行

~~~bash
python3 -B /path/to/Goldbach-Peeling/verify_peeling.py --kernel
~~~

[验证脚本](verify_peeling.py)按依赖顺序编译 143 个模块。此次在同一隔离目录分两阶段重编译 114 个原有模块和 29 个新增模块。[1,102 条定理声明](peeling-axioms.txt)中，本版新增 90 条，包含辅助引理。公理依赖只涉及 `propext`、`Classical.choice` 和 `Quot.sound`。全部新增模块通过了独立内核回放。[编译输出](peeling-verification.txt) · [内核回放](peeling-kernel.txt) · [校验清单](peeling-SHA256SUMS)

2026 年 12 月 31 日核对官网时，U4 状态为开放。[本地原题表达式](GoldbachCertificates.lean)的 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`，与官方命令行读到的题面一致。全部 143 个模块通过本地辅助源码检查，尚未作为完整题解提交。一般上界仍为 $O_C(N\ell/L^2)$，距离目标还差 $L/\ell$。U4 和强哥德巴赫猜想均未由本版解决。
