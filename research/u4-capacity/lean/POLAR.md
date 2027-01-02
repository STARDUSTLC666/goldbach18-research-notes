# U4 第三十四版 · 用有限个特征排除整个删除集

[原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [等价定理](GoldbachPolarFinal.lean#L32) · [逐个删除集的判据](GoldbachPolarDual.lean#L59) · [非主特征上界](GoldbachPolarScreen.lean#L72) · [整数复算](audit_polar.py) · [上一版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/0598b8297d8d1d795c5cc7163c2663be8d01be06/research/u4-capacity/lean/QUOTA.md)

**U4 仍开放。** 现在可以只给定被删的素数集 $D$，用一组特征和一个常数，对所有可能补入的合数集一起给出排除证据。Lean 已证明，若对每个过大的 $D$ 都能找到这样的证据，就能解决 U4。反过来，U4 若成立，就一定存在下文规定长度的等权清单。缺少的步骤是证明所有过大的 $D$ 都有证据。

## 1. 一个主特征全部通过的算例

取 $N=176400=420^2$，按原题取 $C=0$，每项误差门槛为 $T=420$。删掉小于 $N$ 且模 4 余 1 的全部素数，得到 $K=8001$ 个被删素数。保留的奇素数都模 4 余 3，两两相加模 4 余 2，因而不可能凑出 $N$。素数 2 也不能和保留素数凑成 $N$。

[独立脚本](audit_polar.py)构造了 8001 个互不重复的补入合数，保持无配对条件。逐一按最大公约数重算 420 个模数的主特征误差，最大值恰好是 420，第一次取到最大值的模数是 23。这个集合在模 4 的非主特征上误差为 10306。下面进一步排除**同一 $D$ 的所有补入方案**。

令 $\chi_4$ 在模 4 的 $0,1,2,3$ 类上依次取 $0,1,0,-1$。选 $Q=\{3,5,7,11,13,17,19\}$，每个 $q\in Q$ 再用一次主特征 $\chi_{0,q}$。定义

$$
g(n)=-7+\chi_4(n)+\sum_{q\in Q}\chi_{0,q}(n).
$$

| 直接核对的量 | 数值 | 原因 |
| --- | ---: | --- |
| 被删素数的总分 | 7998 | 除 $5,13,17$ 外，每个被删素数都得 1 分。 |
| 候选合数能得的最高总分 | 4303 | 只有模 4 余 1 且不被 $Q$ 中任一素数整除的可用合数得正分。它们互不冲突。 |
| 8 项检验允许的总误差 | 3360 | 每项至多 420，常数项因等量替换抵消。 |
| 严格超出的分数 | **335** | $7998-4303-3360$。 |

因此，这个 $D$ 即使换一批合数，也不可能通过全部检验。等价地，下文第 5 节的上界要求 $8001\le4303+3+3360=7666$，矛盾。数字由 [Python 整数计算](polar-checks.json)核对，通用不等式由 Lean 验证。这个算例没有给出对所有 $N,D$ 的估计。

## 2. 只看被删素数的等价命题

记 $P$ 为小于偶数 $N$ 的素数集，$D\subseteq P$，$K=|D|$。只考虑 $P\setminus D$ 内无两数之和为 $N$ 的情况，允许两数相等。令 $U$ 为[可用合数集](GoldbachPolarDomain.lean#L15)，即 $[2,N)$ 内所有满足 $2x\ne N$ 且 $N-x\notin P\setminus D$ 的合数 $x$。补入集 $A\subseteq U$ 要取恰好 $K$ 个数，同时每对互补位置 $\{x,N-x\}$ 至多取一个。

记 $L=\log N$、$\ell=\log L$、$F=N\ell^2/L^3$、$T_C=\sqrt N L^C$。所有对数为自然对数。对 $1\le q\le\sqrt N$ 的每个狄利克雷特征 $\chi$，[官网要求](GoldbachCertificates.lean#L274)

$$
\left|\sum_{x\in A}\chi(x)-\sum_{d\in D}\chi(d)\right|\le T_C.
$$

U4 断言，对每个固定 $C\ge0$，存在 $B>0$，对所有充分大的偶数及合格替换都有 $K\le BF$。

对实函数 $g$，令 $R(U,g)$ 表示按互补对求和的最高分。每对只取可用端点中最大的正分，若两端均无正分则计 0，平局时只取较小的数。这里不限制选取的数目。给定 $D$ 和各项系数，可以直接算出 [这个和](GoldbachPolarPrize.lean)。

**[等权清单定理](GoldbachPolarFinal.lean#L17)。** 任意固定一个自然数 $k$，U4 与下面的命题等价。

> 对每个 $C\ge0$ 存在 $B>0$。对所有充分大的偶数 $N$ 和上面满足 $K>BF$ 的每个 $D$，都能取到整数 $b$ 以及长度为 $m=\lceil N/L^{2k}\rceil$ 的清单，使 $|b|\le 3Nm+1$。每项 $f_j$ 可以取 $0$ 或任一受检特征的实部、虚部及其相反数，允许重复。令 $g=b+\sum_{j=1}^m f_j$，要求严格满足
>
> $$\sum_{d\in D}g(d)>R(U,g)+mT_C.$$

[一共至多有 $4N+1$ 种单项选择](GoldbachPolarFamily.lean#L69)。清单与整数的候选范围均有限，穷举仍可能非常昂贵。由于特征值可为复数，等权清单也可能涉及非有理数计算。这里没有声称对任意给定实数 $C$ 存在可高效执行的判定算法。

**量词很重要。** [排除证据有效](GoldbachPolarVotes.lean)对任意长度成立，因而第 1 节可直接用 8 项。证明给定长度的清单一定存在时，要用更大指数 $C+k+2$ 处的结论。等价性用到了官网命题对所有固定 $C$ 量化。没有断言同一 $C$、同一 $N$ 下，只要没有整数解就一定存在短清单。

## 3. 为什么能去掉对补入集的搜索

**第一步，把每个位置的选取改成 $0$ 到 $1$ 的权重。** 对每个 $x\in U$ 取 $u_x\in[0,1]$。要求 $\sum u_x=K$，互补两端的权重和至多为 1。将特征和中的第一项改成 $\sum u_x\chi(x)$。称其为[分数解](GoldbachPolarDomain.lean)。

对固定 $N,D,T\ge0$，假设保留素数之间无配对。令 $\mathcal X$ 为受检特征组成的函数集，同一函数只留一份。[有限分离定理](GoldbachPolarDual.lean#L59)表明下列两件事恰有一个成立。

1. 存在误差不超过 $T$ 的分数解。
2. 存在实常数 $a$ 和复系数 $w_\chi$。令 $g(n)=a+\operatorname{Re}\sum_{\chi\in\mathcal X}\overline{w_\chi}\chi(n)$，有

$$
\sum_{d\in D}g(d)>R(U,g)+T\sum_{\chi\in\mathcal X}|w_\chi|.
$$

证明把所有符合互补约束的权重映到总数和各个复特征和组成的向量。它们的像是[紧凸集](GoldbachPolarSpace.lean)。要求总数为 $K$，各复坐标距 $D$ 的对应特征和不超过 $T$，这给出另一个闭凸集。两者不相交时，用严格分离得到[实线性泛函](GoldbachPolarForm.lean)。每个圆盘的最不利方向恰好贡献 $T|w_\chi|$，见[边界计算](GoldbachPolarEdge.lean)。互补对一侧的最优分数能直接达到。反方向由逐项误差和互补对上界推出。这里的严格大于不能改成大于等于。

**第二步，控制取整误差。** 对任意 $N\ge2$ 和满足总数、互补限制的权重，可以取到恰好 $K$ 个合数，仍无互补对，同时对全部特征有

$$
\left|\sum_{x\in A}\chi(x)-\sum_{x\in U}u_x\chi(x)\right|
\le 6L/\lambda+16\lambda K,\qquad 0<\lambda\le 1/16.
$$

这是先选参数再取同一个 $A$ 的[有限估计](GoldbachPolarBridge.lean#L39)。取 $\lambda=\sqrt{L/(K+256L)}$，右端至多 $22\sqrt{L(K+256L)}$。以下是证明中的关键约束。

- 若一对互补位置都带正的分数权重，优先在两者之间转移。否则任意两个尚未取整的位置都可交换权重。每次把一个位置推到 0 或 1，另一个位置作相反变化。总和为整数，故不可能只剩一个非整数位置。[每步可行性](GoldbachPolarMove.lean)与[终止证明](GoldbachPolarDescent.lean#L53)同时处理了两种情况。
- 对当前权重 $v$，记 $V(v)=\sum v_x(1-v_x)$，令 $f$ 遍历全部带符号实、虚部。选取转移方向，使下面的量不增加。

$$
\sum_f\exp\left(\lambda\sum_x (v_x-u_x) f(x)+8\lambda^2 V(v)\right).
$$

  转移 $d$ 时，每项指数中的二次变化为 $-16\lambda^2d^2$。[指数函数的余项估计](GoldbachPolarTangent.lean#L14)让线性项决定可用的方向。[取整结束](GoldbachPolarRound.lean)时 $V(v)=0$。从每一个指数项都不超过初始总和，就能同时控制全部特征。
- 对门槛 $T_C$ 下的分数解，先用 $\lambda=1/\sqrt N$ 粗取整，得到误差不超过 $T_{C+2}$ 的真实替换。[已有的逐行上界](GoldbachPolarCoarse.lean)于是给出 $K\le(4(C+3)+1)N\ell/L^2$。对原分数解重新优化 $\lambda$，得到[额外误差](GoldbachPolarFine.lean#L74) $O_C(\sqrt{N\ell/L})=o(\sqrt N)$。两次误差无需相加。由此推出[分数版与原题等价](GoldbachPolarReduction.lean#L23)。

**取整误差确实可能非零。** 取 $N=16$，$D=\{5,7,13\}$。此处单独考察达到可行所需的最小门槛。令 $u_4=u_{15}=1/2$，$u_9=u_{10}=1$，其余为零，最大误差为 $3/2$。模 2、3 的主特征相加再减去 1 的得分，在 $D$ 上为 3，在可用合数上至多为 0，因此最优分数门槛恰好为 $3/2$。枚举 36 个满足互补限制的子集，限制大小为 3 后整数解的最优门槛是 2。另核对了 1701 组有符号系数和常数，按互补对求出的最高分均与枚举一致。

## 4. 从复系数到等权清单

给定固定 $k$ 和 $C$，在更大的门槛 $B'=T_{C+k+2}$ 下若无分数解，先把分离泛函归一化。得到常数 $a$ 和函数 $h$，其中 $|h|\le1$。任给实权重 $y(n)$，至少一个带符号的实部、虚部或零函数在 $y$ 下的加权和不超过 $h$ 的加权和。见[归一化](GoldbachPolarNormalize.lean)及[单项选择](GoldbachPolarMix.lean)。对所有符合互补限制的 $A\subseteq U$，此时 $a+h$ 在 $D$ 和 $A$ 之间的得分差严格大于 $B'/2$。充分大时 $B'\le N$，可把常数限制到 $|a|\le3N$，理由见[截断证明](GoldbachPolarClip.lean)。

取 $\lambda=L^{k+1}/\sqrt N$，依次选 $m$ 个实值项。对每个 $n<N$，计算已选各项在 $n$ 上的总分与当前步数乘以 $h(n)$ 之差，记为 $e_n$。用 $\sum_{n<N}(\exp(\lambda e_n)+\exp(-\lambda e_n))$ 的梯度选下一项。[每步估计](GoldbachPolarWalk.lean#L42)使这个和最多乘上 $\exp(4\lambda^2)$。充分大时 $2\lambda\le1$ 且 $\lambda^2m\ge L$，所以所有位置同时满足 $|e_n|\le6\lambda m$。再取 $b=\lfloor ma\rfloor$，[总的逐点误差](GoldbachPolarApprox.lean#L49)至多 $7\lambda m$。

两侧合计至多 $2N$ 项，除以 $m$ 后总误差至多 $14N\lambda$。[预留的余量](GoldbachPolarLength.lean#L39)满足 $T_C+14N\lambda\le B'/2$，足以保住严格不等式。由此得到[压缩定理](GoldbachPolarCompress.lean#L68)。反过来，[如果所有这种清单都失败](GoldbachPolarFinal.lean#L22)，则对充分大的 $N$，存在真实补入集同时通过误差 $T_{C+k+2}+\varepsilon\sqrt N$ 的检验，其中 $\varepsilon>0$ 可预先任取。

## 5. 可直接使用的新上界与限制

取单个带符号的实部或虚部 $f$，另取任意一批受检模数 $Q$，令 $U_Q$ 是 $U$ 中与每个 $q\in Q$ 都互素的位置。记 $d_q$ 为 $D$ 中与 $q$ 不互素的素数个数。[直接上界](GoldbachPolarScreen.lean#L72)为

$$
K\le R(U_Q,f)+\sum_{q\in Q}d_q+
(|Q|+1)T_C+\sum_{d\in D}(1-f(d)).
$$

各个主特征将补入侧与 $q$ 不互素的数目限制为至多 $d_q+T_C$。将这些损失相加，剩下的位置按互补对计分，再用一次 $f$ 的检验即可。第 1 节中 $D$ 上 $f=1$，最后一项全消失。一般情形下该项可能很大。

另有一条[非主特征的必要条件](GoldbachPolarPressure.lean#L27)。若同一个 $D$ 在门槛 $T_C$ 下存在满足全部主特征检验与无配对条件的等量替换，记 $P=\sum |w_\chi|$，$P_*$ 只对非主特征求和。任何第 3 节门槛为 $T$ 的严格分离证据都必须有

$$
(T-T_C)P < 2K P_* .
$$

这是因为主特征部分逐项损失至多 $T_C$，任意特征的差值绝对值不超过 $2K$。结合以前的[完整表族构造](GoldbachFanSharp.lean#L43)，已证明任给固定 $C\ge0,B>0$，在[密度为 1 的偶数上](GoldbachPolarExamples.lean)存在这样的 $D$ 满足 $K>BF$。所以单靠主特征无法为所有过大的 $D$ 给出严格分离证据。

**仍缺的部分。** 如何对所有过大的 $D$ 构造具备所需余量的组合，尤其当被删素数在各个模数上都较均匀时，仍未解决。原有统一表数上界仍差 $L/\ell$ 这一因子，大模数平方和中间区间上界也尚未证明。这里没有解决强哥德巴赫猜想。

## 6. 复核

[验证记录](polar-verification.txt) · [公理报告](polar-axioms.txt) · [内核重放](polar-kernel.txt) · [复算结果](polar-checks.json) · [摘要清单](polar-SHA256SUMS)

- 主链共 313 个 Lean 模块。复用经第三十三版摘要核对的 284 个模块，严格编译新增的 29 个模块。新增 103 条定理声明，全部 1759 条定理声明的公理报告只出现 propext、Classical.choice、Quot.sound。新增模块均经 leanchecker 重放。本版等价定理不需要外部平方差证明。
- 全部主链源码通过官网命令行的本地语法和导入检查，检查时未要求提交最终定理。题面 SHA-256 为 5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a。未向 Goldbach.tech 提交 U4 整题。
- [独立算例脚本](audit_polar.py)只用 Python 标准库。大算例按递增顺序选两个素数的乘积，逐一排除互补冲突。最终检验重新计算每一个最大公约数，不依赖构造时的行计数。结果附补入数的 SHA-256，输入按升序逐行写十进制数，每行以换行符结束。

在已有 Lean 4.36.0、已编译 mathlib 提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842 的项目目录中，使用 Python 3.10 或以上版本。将 proof_dir 设为复核包的解压目录或本文件所在目录。

~~~bash
proof_dir=/absolute/path/to/Goldbach-Polar
(cd "$proof_dir" && sha256sum --quiet -c polar-SHA256SUMS)
python3 -B "$proof_dir/audit_polar.py" | cmp - "$proof_dir/polar-checks.json"
python3 -B "$proof_dir/verify_polar.py" --kernel
~~~

[完整脚本](verify_polar.py)将从源码重建主链并检查公理报告。已有匹配的 LEAN_PATH 时可加 --use-lean-path。本次实测采用分步编译、旧依赖摘要校验与新模块内核重放。
