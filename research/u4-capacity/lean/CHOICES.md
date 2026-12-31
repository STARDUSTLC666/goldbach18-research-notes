# U4 第十六版 · 允许每个元素选择不同的模数

[Goldbach.tech 题目](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [上一版的固定模数判据](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/d6b1727322b84ceb4f6e1eecfebf3ff7d955c68f/research/u4-capacity/lean/PATTERNS.md) · [最终等价归约](GoldbachChoiceRemaining.lean) · [复核脚本](verify_choices.py)

**U4 仍开放。** 如果集合的一部分集中在模 137 的某些余数上，另一部分集中在模 139 的某些余数上，只选一个模数可能低估这种集中程度。本版证明，在下述模数范围内，可以看到整个样本后再为每个元素挑选最有利的模数和小素数表。关键是只需剔除同一批例外元素，误差不会随模数个数累加。

第 1 节给出判据，第 2 节说明证明方法，第 3 节写出还需证明的命题。第 4 节有区分两种得分的算例和复核方法。

## 1. 计算哪些量

固定 $C\ge0$，设 $N$ 为充分大的偶数。删去小于 $N$ 的素数中的一部分 $D$，加入同样多的合数 $A\subseteq[2,N)$，要求替换后没有两个数的和为 $N$，包括同一个数用两次。还要求对每个正整数 $q\le\sqrt N$ 和模 $q$ 的每个狄利克雷特征 $\chi$ 都有

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le\sqrt N(\log N)^C .
$$

把这样的替换称为合格替换。记 $S=D\cup A$，用自然对数，令

$$
L=\log N,\quad \ell=\log L,\quad
F=\frac{N\ell^2}{L^3},\qquad V=\frac{N\ell}{L^2},\qquad E_0=\frac{N}{L^5}.
$$

[原命题](GoldbachCertificates.lean) 要求 $|D|\ll_C F$。下文对任意 $U\subseteq S$ 计数，所有假设仍施加在原替换上。

### 每个元素可以做哪些选择

记 $\tau$ 为正约数个数。一次观测选择 $q,W$，要求

$$
1\le q\le X=\left\lfloor e^{L/16}\right\rfloor,\qquad \tau(q)\le L^{16},
\qquad W\subseteq\{p\text{ 为素数}\mid p\le y,\ p\nmid Nq\},
\quad y=\left\lfloor e^{L/(576\ell)}\right\rfloor .
$$

[CommonSet.most](GoldbachCommonSet.lean) 证明 $[1,X]$ 中至多 $2X/L^{15}$ 个整数被约数条件排除。充分大时区间内的所有素数都可用。上一版固定模数的结果仍适用于整个区间。

记 $H(n)=\{p\in W\mid p\mid N-n\}$，原始标签为 $v(n)=(n\bmod q,H(n))$。对既约余数 $r$ 和 $H\subseteq W$，定义参考概率

$$
\mu_{q,W}(r,H)=\frac1{\varphi(q)}
  \prod_{p\in H}\frac1{p-1}
  \prod_{p\in W\setminus H}\left(1-\frac1{p-1}\right).
$$

它来自模 $q\prod_{p\in W}p$ 的既约余数上的均匀分布。[PatternLaw.total](GoldbachPatternLaw.lean) 验证了归一化。真实替换中没有独立性假设。

计算得分时，把非既约余数统一移到 $1\bmod q$，保留 $H$，得到 $\tilde v_{q,W}(n)$。固定非空 $U$，记 $\nu_{U,q,W}$ 为将**整个 $U$** 按这个标签分组得到的经验分布。现在每个 $n\in U$ 自选一对 $q_n,W_n$，令 $z_n=\tilde v_{q_n,W_n}(n)$，计算

$$
J=\frac1{|U|}\sum_{n\in U}
\log\frac{\nu_{U,q_n,W_n}(z_n)}{\mu_{q_n,W_n}(z_n)} .
$$

即使仅有一个元素选择了某个模数，该项的分母样本量仍是 $|U|$。所有元素用同一个选择时，$J$ 等于上一版的相对熵。选择随元素变化时，$J$ 是逐项对数比的平均，一般不能解释成两个固定分布的相对熵。

### 得分上界

置 $c(t)=6\cdot2097152\cdot(2(t+1)+12)+1$，$K_C=64(2c(C+69)+5)$。[LocalChoice.entropy、large 和 sharp](GoldbachLocalChoice.lean) 对所有上述选择同时给出

$$
|U|J\le |U|\log\frac{(K_C+192)V}{|U|}+42E_0 L .
$$

若 $|U|\ge F$，由于充分大时 $42E_0L\le F$，得到

$$
|U|\exp J\le e(K_C+192)V .
$$

因此 **只要 $J\ge\ell-\log\ell$ 就有 $|U|\ll_C F$**。这是因为 $\exp(\ell-\log\ell)=L/\ell=V/F$。可以对每个元素独立选取使该项得分最大的观测。

### 两种覆盖判据

1. **加权覆盖。** 有限多项检验各选自己的 $q_i,W_i$ 和有界非负函数 $f_i$，按原始标签取值。非既约余数也可赋值，参考均值 $\mu_i[f_i]$ 只在既约余数上算。若对每个 $n\in U$ 有 $\sum_i f_i(v_i(n))\ge1$，[CommonCover.fractional](GoldbachCommonCover.lean) 给出

$$
|U|\le K_C V\sum_i\mu_i[f_i]+7E_0 .
$$

上一版需要各函数上界之和不超过 $L^2\ell^2$。在本版的模数范围内，这项限制已去掉。

2. **同余类覆盖。** 一项检验可要求 $n\equiv b_i\pmod{m_i}$，同时对每个 $p\in J_i$ 有 $p\nmid N-n$。其中 $1\le m_i\le X^2$，$\tau(m_i)\le L^{22}$，$J_i$ 由不超过 $y$ 且不整除 $Nm_i$ 的素数组成，可以为空。若每个 $n\in U$ 至少通过一项检验，[ClassUnion.bound](GoldbachClassUnion.lean) 给出

$$
|U|\le K_C V\sum_i\frac{1}{\varphi(m_i)}
  \prod_{p\in J_i}\left(1-\frac1{p-1}\right)+7E_0 .
$$

模数可以有公因子，各类也可以重叠。以上两式中，只要乘在 $K_C V$ 后的和不超过 $\ell/L$，就有 $|U|\le(K_C+7)F$。

## 2. 为什么误差只需计算一次

### 同时控制许多模数的同余类和

先考虑任意实函数 $f$，只使用 $0\le a<N$ 上的值。令

$$
P_d(n)=d\sum_{\substack{0\le a<N\\a\equiv n\pmod d}}f(a),\qquad
g_d(n)=\sum_{j\mid d}\mu_{\mathrm{Mob}}(d/j)P_j(n),\qquad
E_d=\frac1d\sum_{r=0}^{d-1}g_d(r)^2 .
$$

这里 $\mu_{\mathrm{Mob}}$ 是莫比乌斯函数。反演给出 $P_m=\sum_{d\mid m}g_d$。将一个周期为 $e$ 的函数沿步长 $d$ 在完整周期上取平均，结果以 $\gcd(d,e)$ 为周期，见 [PeriodAverage.shared](GoldbachPeriodAverage.lean)。由此得到 [PeriodBlocks.orthogonal 和 exact_energy](GoldbachPeriodBlocks.lean)，不同的 $g_d$ 在完整公周期上两两正交，并且 $E_d=\sum_{a<N}f(a)g_d(a)$。

区间长度 $N$ 未必是公周期的整数倍。[PeriodEnergy.joint](GoldbachPeriodEnergy.lean) 逐对估计末尾的不完整周期，得到

$$
\sum_{n<N}\left(\sum_{1\le d\le Q}g_d(n)\right)^2
\le (N+2Q^4)\sum_{1\le d\le Q}E_d .
$$

若 $Q^4\le N$，对能量恒等式求和并用柯西不等式，得到 $\sum E_d\le3N\sum_{a<N}f(a)^2$。再分别估计各周期的平方和，得到 $\sum_{n<N}\sum_{d\le Q}g_d(n)^2\le9N^2\sum_{a<N}f(a)^2$。对 $1\le m\le Q$ 且 $\tau(m)\le T$ 的每个 $m$，有

$$
P_m(n)^2\le T\sum_{1\le d\le Q}g_d(n)^2.
$$

于是对于 $T\ge0$、$t>0$，所有使某个合格 $m$ 满足 $|P_m(n)|\ge t$ 的 $n<N$ 都包含在同一集合中。这个集合由上式右侧至少为 $t^2$ 定义，[PeriodMax.weak](GoldbachPeriodMax.lean) 给出其大小至多

$$
\frac{9TN^2}{t^2}\sum_{a<N}f(a)^2 .
$$

[PeriodMax.outside](GoldbachPeriodMax.lean) 的证明用平方界，结论只取后续所需的单侧上界。这里没有对每个模数分别计算一次例外数目。

### 两个函数如何控制筛法误差

在模 $m$ 的同余类中，要求所有 $p\in J$ 都不整除 $N-n$。用下式近似这个条件的指示函数

$$
\sum_{\substack{d\mid\prod_{p\in J}p,\ d\mid N-n\\d\le X}}\mu_{\mathrm{Mob}}(d).
$$

若 $\tau(N-n)\le L^{22}$，则 $N-n$ 的不同素因子个数至多为 $33\ell$，命中的小素数之积的对数至多为 $33L/576<L/16$。这时截断没有误差。其余点的误差绝对值至多为

$$
f_1(n)=\tau(N-n)\mathbf 1_{\tau(N-n)>L^{22}}.
$$

这个上界与 $J$ 无关。[LocalSieve.moment](GoldbachLocalSieve.lean) 用约数函数的五次矩证明 $\sum_{n<N}f_1(n)^2\le2^{31}N/L^{35}$。[LocalMobius](GoldbachLocalMobius.lean) 和 [LocalTransfer](GoldbachLocalTransfer.lean) 将截断和从删除侧转移到新增侧。对 $m\le X^2$，特征检验给出的转移代价满足 $X^4(\sqrt N L^C+1)\le N/(mL^3)$。

令 $A_*$ 为 $A$ 中能写成两个素数之积且两个素因子都严格介于 $\sqrt N/L^{C+74}$ 与 $\sqrt N L^{C+74}$ 之间的元素。第二个函数取 $f_2=\mathbf 1_{A\setminus A_*}$，由 [CommonErrors.omitted](GoldbachCommonErrors.lean) 知 $\sum f_2^2\le2N/L^{35}$。

对两函数均取 $Q=X^2,\ T=L^{22},\ t=N/L^3$。各自例外集的大小至多为 $9\cdot2^{31}N/L^7$，对充分大的 $N$ 至多为 $E_0$。如果同余类代表 $b<N$ 在两个例外集之外，[CommonRows.comparison](GoldbachCommonRows.lean) 证明 $S$ 中通过该同余类与排除条件的元素数，至多为 $A_*$ 中通过相同条件的元素数的两倍加 $5N/(mL^3)$。再用 [OffsetSieve.progression](GoldbachOffsetSieve.lean) 筛出半素数，并用 [PatternCost.estimate](GoldbachPatternCost.lean) 将筛法因子换成参考概率。

### 同一批保留元素

从 $S$ 中去掉上述两个例外集，再去掉 $\tau(N-n)>L^6$ 的元素、$A\setminus A_*$ 以及 $n\le X$ 的元素。[CommonSet.loss](GoldbachCommonSet.lean) 得到一个与所有选择无关的集合 $R\subseteq S$，满足 $|S\setminus R|\le7E_0$。

给定 $n\in R$ 和任意允许的 $q,W$，令 $m=q\prod_{p\in H(n)}p$。这时 $m\le X^2$ 且 $\tau(m)\le L^{16}L^6=L^{22}$。以 $n$ 为同余类代表，排除 $W\setminus H(n)$ 中的素数。[CommonAtoms.witness](GoldbachCommonAtoms.lean) 证明 $v(n)$ 的余数既约，且

$$
\#\{a\in S\mid v(a)=v(n)\}\le K_C V\mu_{q,W}(v(n)).
$$

左侧统计的是整个 $S$。因此多个检验可以先在 $R$ 上求和，最后只加回一次 $7E_0$。对于同余类覆盖，同样只需从每个与 $R$ 有交的类中挑选一个留在 $R$ 的代表。

计算 $J$ 时还要处理非既约余数的投影。这类元素在 $S$ 中至多有 $3q(\sqrt N L^C+1)$ 个。[CommonProjection.projected](GoldbachCommonProjection.lean) 证明，对于每个 $n\in R$、任意 $U\subseteq S$，投影后与 $n$ 同标签的 $U$ 中元素数至多为 $(K_C+192)V\mu_{q,W}(\tilde v(n))$。因此 $U\cap R$ 上逐项选出的概率比之和至多为 $(K_C+192)V$。其余元素由 [PatternScore.floor_mass](GoldbachPatternScore.lean) 给出的参考概率下界 $1/(64N^3)$ 控制。[PatternEntropy.log_total](GoldbachPatternEntropy.lean) 对每个例外元素计入至多 $6L$ 的额外误差，得到第 1 节的 $42E_0L$。

## 3. 还差哪一步

若 $d\in D$ 且补数 $N-d$ 既非素数也不在 $A$ 中，则放回这个 $d$ 不会产生和为 $N$ 的数对。[TauReduction.residual](GoldbachTauReduction.lean) 先用原有的素数表、区间等限制筛选这类可恢复删除，并要求

$$
\tau(N-d)<L^{e\log 2}/\ell^{\log 2}.
$$

记所得集合为 $Z$。在[此前的单素数得分限制](GoldbachRemaining.lean)和[固定模数及加权覆盖限制](GoldbachPatternRemaining.lean)之上，本版加入以下条件。对每个 $U\subseteq Z$ 且 $2|U|\ge|Z|$ 的子集都要求

1. 所有允许的逐项选择都满足 $J<\ell-\log\ell$。
2. 不存在第 1 节中参考均值之和至多为 $\ell/L$ 的加权覆盖。
3. 不存在第 1 节中总代价至多为 $\ell/L$ 的同余类覆盖。

若其中一项失败，第 1 节给出 $|Z|\le2|U|\ll_C F$。[ChoiceRemaining.exact_remaining](GoldbachChoiceRemaining.lean) 保留原来选择素数表的量词，对每个固定的 $H\ge0$ 和整数 $k\ge1$，证明 U4 与在所有这些限制同时成立时控制 $|Z|$ 的命题双向等价。此处 $H$ 是此前的权重上限参数。

**尚未证明这类分散的 $Z$ 也满足目标上界。** 如果每个观测的经验频率都接近参考值，逐项得分也可能很低。这时已有估计一般只给出 $O_C(V)$，与目标相差因子 $L/\ell$。这两个量级的比值不能换算成完成进度。本版没有解决 U4 或强哥德巴赫猜想。

## 4. 算例与独立复核

[有限检查脚本](audit_choices.py) 用有理数做精确计数，涉及对数时采用 50 位十进制精度。[结果记录](choices-checks.json) 涵盖 1,680 对周期、1,260 次阈值检查、55,680 个莫比乌斯截断点和 15,040 个同余类。

**两种得分的差别。** 取 $N=2^{128}$，此时 $X=256$、$y=1$，故 $W$ 只能为空。取 $256<n\le500000$ 中满足 $n\equiv1\pmod{137}$ 或 $n\equiv1\pmod{139}$ 的 608 个素数。

| 比较项 | 数值 |
| --- | ---: |
| 全部 256 个固定模数中的最高得分，在 137 处取得 | 1.88116811 |
| 判据的阈值 | 2.98466350 |
| 逐项最高得分的平均，仅用 137 和 139 即可取得 | 4.23339301 |

该样本说明两个统计条件可以给出不同的判断。它远小于 $F$，也没有证明它来自合格替换，因此不能说明实际的 U4 剩余集合必然满足新判据，或排除其他旧判据也能处理这个样本。

**小规模合格替换。** 对 $N=128$，取 $D=\{5,19,23,31,61\}$、$A=\{9,33,35,51,63\}$。替换后不存在和为 128 的数对，且 $|D|+|A|\le\sqrt{128}$，由三角不等式即满足 $C=0$ 的所有特征检验。用手选的模数 $1,3,5,7,8,9,11$，对每个模数从 $3,5,7,11$ 中去掉整除 $Nq$ 的素数形成 $W$。遍历 1,023 个非空子集，有 638 个的逐项得分严格高于最佳固定得分。这组手选参数仅用于检查公式，没有把渐近定理用于小 $N$。

**复核范围。** 2026 年 12 月 31 日使用官方命令行核对题面，U4 状态为开放。[SemiprimeReduction.Published](GoldbachCertificates.lean) 中原题表达式的 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。验证针对上述研究定理，没有提交为官网完整题解。

在本目录运行以下命令，使用 Python 3.11 或更新版本。

~~~bash
sha256sum -c choices-SHA256SUMS
python3 -B audit_choices.py
~~~

完整复核需要 Lean 4.36.0 与 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已配置依赖的 [Lake 项目](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08448dac710a863aaefa784b2b31b7838b6d70f4/lean) 根目录运行下列命令，把路径换成复核包的实际位置。

~~~bash
python3 -B /path/to/Goldbach-Choices/verify_choices.py --kernel
~~~

脚本核对工具链、清单和题面，在新的临时目录中依次从源码编译 62 个模块，对 796 条定理声明逐一检查公理，并用 `leanchecker` 回放 16 个新模块。这里的计数含辅助引理，新增声明共 68 条。

本次[编译记录](choices-verification.txt)按 46 个已有模块和 16 个新模块分两段生成，两段使用同一隔离目录。[公理清单](choices-axioms.txt)中只出现 `propext`、`Classical.choice` 和 `Quot.sound`。另附[新模块内核回放记录](choices-kernel.txt)和[文件校验清单](choices-SHA256SUMS)。
