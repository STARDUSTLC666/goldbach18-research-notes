# U4 第三十六版 · 从乘法特征的联合偏差到一份例外素数名单

[官网原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [OpenAI 数学仓库选读与适用范围](OPENAI-REVIEW.md) · [共同名单定理](GoldbachPrismCover.lean#L106) · [平方和上界](GoldbachPrismMoment.lean#L61) · [剩余命题](GoldbachPrismMoment.lean#L94) · [整数复算](prism-checks.json)

**U4 仍开放。** 本版证明了一条必要条件。若删除数达到目标量级，则删除集和补入集都必须在一大批合数模数上同时接近均匀分布。可以用少量例外素数描述允许出现偏差的所有无平方因子模数。例外素数本身甚至可以完全均匀。

## 1. 问题与结论

对充分大的偶数 $N$，从小于 $N$ 的所有素数中删去 $D$，补入 $A\subset[2,N)$ 中的合数，保持 $|D|=|A|=K$。新集合里任何两数相加都不等于 $N$，包括同一元素使用两次。固定 $C\ge0$，对于 $1\le q\le\sqrt N$ 的每个狄利克雷特征 $\chi$，要求

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le T=\sqrt N\,(\log N)^C.
$$

记 $L=\log N$，$\ell=\log L$，$F=N\ell^2/L^3$，$V=N\ell/L^2$。目标为 $K\ll_C F$。已有的一般上界为 $O_C(V)$，相差 $L/\ell$。本版取

$$
X=\lfloor \exp(L/16)\rfloor,\qquad Q=X^4,\qquad R=X^3.
$$

对模 $t$ 的任意一组可逆余数类 $B$，令

$$
\Delta(S,t,B)=\#\{x\in S:x\bmod t\in B\}-|S|\frac{|B|}{\varphi(t)}.
$$

定义常数 $P=24(C+5)$，$J=4P+360$，$c=16(J+P)$，$b=32J+8$。

### 同一份例外素数名单

[PrismCover.common](GoldbachPrismCover.lean#L106) 证明当 $K\ge F$ 时，存在一份依赖于本次替换的素数名单 $E\subseteq[2,R]$，满足

$$
\sum_{p\in E}\log p\le c\,L^4/\ell,\qquad |E|\le L+c\,L^4/\ell^2.
$$

只要 $2\le t\le R$ 无平方因子且不被 $E$ 中的任何素数整除，对所有可逆余数类子集 $B$ 同时有

$$
|\Delta(D,t,B)|<2K/L,\qquad |\Delta(A,t,B)|<2K/L.
$$

这些 $t$ 可以共享素因子，也允许一个整除另一个。结论给出按总规模 $K$ 归一化的绝对误差。对单个余数类，若 $\varphi(t)$ 很大，这个界可能超过该类的预期人数。含例外素因子的模数也可能均匀。

另有更小的计数界。[PrismFinal.count](GoldbachPrismFinal.lean#L66) 证明，任取 $[2,R]$ 内两两互素的无平方因子模数，其中至少有一个集合、一个 $B$ 违反上述偏差界的模数至多 $cL^3/\ell$ 个。这包含[所有素数](GoldbachPrismFinal.lean#L114)的情形。不能把这个例外个数直接用于允许共享素因子的全体模数。

[第二十三版](BALANCE.md)处理 $Z=\lfloor\exp(L/(1024\ell))\rfloor$ 以内的素数，还能同时处理按指定规则筛选的各轮子集。本版对完整的 $D,A$ 处理到 $R\sim N^{3/16}$，包括多个素数组成的模数。这里没有主张对任意筛选轮次也成立。

### 在什么条件下能得到目标上界

给定无平方因子的 $t$，对每个 $p\mid t$ 选择一个模 $p$ 非主特征 $\chi_p$，记 $w(x)=\prod_{p\mid t}\chi_p(x)$。非单位上的值沿用狄利克雷特征取零的约定。$t=1$ 时有一个空乘积，恒为 $1$。[PrismReturn.agrees](GoldbachPrismReturn.lean#L26) 把每个这样的乘积落实为模 $t$ 的正式检验。

$$
B_t(S)=\sum_{w}\left|\sum_{x\in S}w(x)\right|^2,\qquad
W_R(S)=\sum_{\substack{1\le t\le R\\t\ {\rm squarefree}}} B_t(S),\qquad
M=W_R(D)+W_R(A).
$$

- [PrismMoment.simultaneous](GoldbachPrismMoment.lean#L61) 给出 $K\ge F$ 时的联合上界 $M\le2bVK$。这里对完整的 $D,A$ 求和，全体无平方因子模数都在和内。
- [PrismMoment.hit](GoldbachPrismMoment.lean#L72) 给出充分条件。若 $M\ell\ge K^2L$，就有 $K\le2bF$。对 $K<F$ 可直接得到结论，对其余情形由 $V\ell=FL$ 消去一个 $K$ 即得。
- [PrismMoment.equivalent](GoldbachPrismMoment.lean#L94) 证明，只须在 $M\ell<K^2L$ 时证明 $K\ll_C F$ 就等价于原题。没有证明该区间中的上界。单靠 $t=1$ 的两项得到 $M\ge2K^2$，代回仍为 $O_C(V)$。

## 2. 从加法大筛到乘法特征

本节略去“对固定的 $C$，当 $N$ 充分大时”。所有使用的上游有限结果和移植细节见 [OpenAI 选读](OPENAI-REVIEW.md)。

**先按最小素因子估计。** 令 $e(z)=\exp(2\pi iz)$，并记

$$
E_q(U)=\sum_{\substack{a\bmod q\\(a,q)=1}}\left|\sum_{x\in U}e(ax/q)\right|^2,\qquad
H_Q(U)=\sum_{q\le Q} E_q(U).
$$

大筛给出 $U\subset[0,Y)$ 时 $H_Q(U)\le(Y+Q^2)|U|$。取 $A_0$ 为 $A$ 中最小素因子落在 $(\sqrt N/L^{C+3},\sqrt N]$ 的部分。对任意 $U\subseteq A_0$，按最小素因子 $p$ 分成 $U_p$。有 $p>Q$，把这一行的数除以 $p$ 只会重排每个模数上的可逆加法频率。新区间长度至多 $N/p+1$，且 $Q^2\le\sqrt N$，所以 $pH_Q(U_p)\le3N|U_p|$。用权重 $1/p$ 的柯西不等式及[素数倒数和估计](GoldbachPrismScale.lean)，[按行合并](GoldbachPrismRows.lean#L146)得到

$$
H_Q(U)\le 3N|U|\sum_p\frac1p\le P\frac{N\ell}{L}|U|.
$$

**再补入互素因子。** 若集合 $U$ 的元素都避开不超过 $Q$ 的素因子，对无平方因子的 $q\le Q$，[中心化展开](GoldbachPrismLift.lean#L40)与[乘法特征正交](GoldbachPrismSpectrum.lean#L102)给出

$$
E_q(U)=\sum_{t\mid q}\frac{t\,B_t(U)}{\varphi(t)\varphi(q/t)}.
$$

各项非负。固定 $t\le R$，只保留 $q=tu$，其中 $u\le Z$ 无平方因子且与 $t$ 互素，$RZ\le Q$。不同的 $(t,u)$ 产生不同的 $(q,t)$，因此不重复计算任何一项。将与 $t$ 互素的整数按其不同素因子的乘积归组。每一组对倒数和的贡献至多为 $1/\varphi(u)$。由[调和和下界](GoldbachPrismMass.lean#L140)和[非负项求和](GoldbachPrismLift.lean#L78)，

$$
\log(Z+1)\,W_R(U)\le H_Q(U).
$$

取 $Z=X$，便有 $\log(X+1)\ge L/16$。上一步对 $A_0$ 每个子集成立，故[每个子集](GoldbachPrismBound.lean#L88)都有 $W_R(U)\le16PV|U|$。

**把控制传到删去的素数，再还原两个完整集合。** 令 $D_0=\{p\in D:p>Q\}$。已有的主特征检验及[本版截断估计](GoldbachPrismBound.lean)给出

$$
|A\setminus A_0|\le12N/L^4,\qquad |D\setminus D_0|\le Q\le N/L^4.
$$

对去掉的两部分用长度 $N$ 的大筛。每个加法频率在 $D,A$ 上的和之差至多 $8\sqrt q\,T$。[按模数求和](GoldbachPrismExchange.lean#L74)给出

$$
H_Q(D_0)\le4\big(H_Q(A_0)+H_Q(A\setminus A_0)+H_Q(D\setminus D_0)\big)+256Q^3T^2.
$$

利用 $Q^3 T^2\le N^2/L^4$ 及 $K\ge F$，得到 $W_R(D_0)\le16JVK$。再把乘积 $w$ 用原题检验，利用 $|D\setminus D_0|\le Q\le T$ 和模 $t$ 的选择数至多 $t$，[还原](GoldbachPrismReturn.lean#L105)得

$$
W_R(S)\le2 W_R(D_0)+8Q^2T^2,\qquad S\in\{D,A\}.
$$

由 $Q^2T^2\le VF$ 得 $W_R(S)\le bVK$。这一步避免了把去掉的元素在所有特征上逐项作最坏估计。

## 3. 为什么能只列出例外素数

对 $U=D_0$ 或 $A_0$，记 $n_r=\#\{x\in U:x\equiv r\pmod t\}$。[剩余类碰撞恒等式](GoldbachPrismKernel.lean#L102)给出

$$
\sum_{\substack{d\mid t\\d>1}}B_d(U)=\varphi(t)\sum_{r\bmod t}n_r^2-|U|^2.
$$

右侧控制任意一组可逆余数类的偏差平方。从完整集合移到相应的 $U$ 最多改变 $K/L$。若原偏差至少 $2K/L$，则左侧至少 $(K/L)^2$。在两两互素的模数族内，[非平凡因子不会重复](GoldbachPrismEvents.lean#L102)，所以异常模数个数乘以 $(K/L)^2$ 至多为 $16(J+P)VK$。用 $K\ge F$ 得例外数上界。

现在取所有异常模数中[基数最大的两两互素子族](GoldbachPrismCover.lean#L24)，收集其素因子得 $E$。任何未被覆盖的异常模数都还能加入这个子族，矛盾。名单中素数的对数和至多为所选模数个数乘 $L$。小于等于 $L$ 的素数最多 $L$ 个，其余每个至少贡献 $\ell$，故得到第一节的两个界。

## 4. 一个单看各素数会遗漏的例子

在模 35 的可逆余数中取 $\chi_5(x)\chi_7(x)=1$ 的 12 个元素，其中两者均为二次特征。模 5 的每个非零类有 3 个，模 7 的每个非零类有 2 个，但乘积特征的和为 12。再把同一选择规则用于模 $5005=5\cdot7\cdot11\cdot13$ 的可逆余数，得到 1,440 个元素。枚举 5005 的 15 个大于 1 的因子，四个素数上的最大相对偏差全为零。恰好在 35、385、455、5005 上偏差达到 $1/2$。用 35 作为极大互素子族，取 $E=\{5,7\}$ 就覆盖了四者。这解释了为何不能只列出自身分布不均匀的素数。

[整数复算](audit_prism.py)也按上版保存的摘要重建了 $N=176400$ 时的模 35 算例。用余数计数的莫比乌斯反演和逐素数核乘积独立计算，结果一致。

| 集合 | 大小 | $B_5$ | $B_7$ | $B_{35}$ | $\sum \chi_5\chi_7$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 模 35 的 12 个元素 | 12 | 0 | 0 | 144 | 12 |
| 上版删除集 | 7,979 | 963 | 4,625 | 63,679,227 | 7,979 |
| 上版补入集 | 7,979 | 8,891 | 11,981 | 6,093,319 | −2,461 |

**算例边界。** 上版这组替换的特征和相差 10,440，超过 $C=0$ 时容许的 420。它不能用作通过所有检验的例子。此处 $X=2$、$R=8$，模 35 也在渐近定理所用范围之外。另以独立的有限截点 $Q=20$ 核对补入集的 73 行、13 个无平方因子模数的展开和 66 对满足 $RZ\le Q$ 的截点。脚本还对 9,984 对 $(t,Z)$ 核对了调和和界。所有数值均用整数或有理数计算。

## 5. 接下来还缺什么

平方和对特征的相位不敏感。同一批边缘分布可以来自不同的互补配对。因而尚缺一条将“没有和为 $N$ 的数对”与低平方和情形中的删除数联系起来的估计。一个可以继续检验的方向是，对避开 $E$ 的模数保留 $r$ 与 $N-r$ 的相对位置，单独控制含例外素因子的部分。若逐项取绝对值，或把不同模数下的边缘分布直接相乘，就会重新丢失这些相关信息。这里没有假定不同模数上的事件独立。

## 6. 复核

使用 Python 3.11 以上，不要加 `-O`。本地包内含 35 份原始上游源文件。GitHub 上单独检出本分支时，另备 [openai/math 固定提交](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185) 的 `lean` 目录，通过 `--openai-lean` 传入其路径。Git 在 Windows 上检出这些文件时应保留 LF。具体文件见[上游校验清单](prism-openai-SHA256SUMS)。

在已有的 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 项目根目录执行。下例假定使用解压的离线包，将 `$src` 指向其中的 `lean` 子目录。

```powershell
$src = 'E:\U4\lean'
py -3.13 -B "$src\verify_prism.py" --static
py -3.13 -B "$src\audit_prism.py"
py -3.13 -B "$src\verify_prism.py" --kernel
```

`--static` 检查文件摘要、依赖关系和声明清单。默认从源码将旧的 322 份 U4 文件构建成 18 个模块，35 份 OpenAI 文件构建成 1 个模块，本版 13 份文件逐一编译，再检查公理。`--kernel` 追加合并依赖与新增 13 个模块的内核重放。`--separate` 可取消旧 U4 文件的分组。此次沿用上一版已在本地构建的 18 个模块，逐份核对其重建源码，未再单独编译旧的 322 份文件。

[验证记录](prism-verification.txt) · [内核重放](prism-kernel.txt) · [2,032 个定理声明的公理审计](prism-axioms.txt) · [计算结果](prism-checks.json) · [整体校验清单](prism-SHA256SUMS)
