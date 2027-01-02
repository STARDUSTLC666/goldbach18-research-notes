# U4 第三十三版 · 乘法表上界能扣掉多少

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [两条上界合用](GoldbachQuotaFinal.lean#L15) · [表数差值极限](GoldbachQuotaFinal.lean#L56) · [平方差筛选](QuotaOpenAI.lean) · [上一版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/c46ca6a262d5b01aa7bc81c1f67aac173d19a602/research/u4-capacity/lean/SHIFT.md)

**U4 仍开放。** 本版给出了两项可分别使用的改进。第一项精确计算了两条逐行上界的差。第二项利用全部特征检验，把上一版反复筛选产生的误差项从 $15MG$ 降至 $(1+14/\ell^2)MG$，并给出可以直接用余类计数计算的上界。两项都适用于原有尺寸的表。统一表数上界的主项仍未降低。

## 1. 问题和量级

按[官网原命题](GoldbachCertificates.lean#L274)，固定 $C\ge0$，考虑充分大的偶数 $N$。从小于 $N$ 的素数中删掉集合 $D$，补入 $[2,N)$ 中的合数集 $A$，且 $K=|A|=|D|$。替换后的集合内不允许两数之和为 $N$，包括两个数相同的情形。对每个整数 $1\le q\le\sqrt N$ 和每个模 $q$ 的狄利克雷特征 $\chi$，要求

$$
\left|\sum_{x\in A}\chi(x)-\sum_{d\in D}\chi(d)\right|\le T,\qquad T=\sqrt N L^C.
$$

记 $L=\log N$、$\ell=\log L$、$J=N/L^2$、$G=N\ell/L^3$、$F=\ell G$。目标是 $K\ll_C F$。所有对数均为自然对数。设 $t$ 张乘法表的格子互不重叠，每格是行素数和列素数之积，行素数不超过列素数，乘积在 $A$ 内。每表格数与表数尺度分别为

$$
m=\left\lfloor\frac{L}{8(2C+15)\ell}\right\rfloor\left\lceil N^{1/4}\right\rceil,\qquad
W=\frac{N^{3/4}\ell^2}{L^3}.
$$

由 $tm\le K$ 可将各项上界用于表数。[已知统一界](GoldbachFanTable.lean#L56)是 $t\le (32(C+1)(2C+15)+o(1))W$。要靠整表覆盖完成 U4，需要对覆盖中使用的表族达到 $O_C(W\ell/L)$，同时控制未覆盖格数。两种尺度之比是 $L/\ell$。[主特征下界](GoldbachFanSharp.lean#L34)表明只用主特征无法压低上述统一界的主系数。

## 2. 逐行计数的精确改进

取 $y=\sqrt N/L^{C+1}$，以 $\pi$ 表示素数计数函数。记 $P(z)$ 为区间 $(z,\sqrt N]$ 内的素数集，$h=|P(2y)|$。对比以下两个[明确的有限和](GoldbachQuotaWindow.lean#L15)。

$$
B(z)=\pi(z)(T+1)+\sum_{p\in P(z)}\pi(N/p),\quad
B_0=B(y),\quad B_1=B(2y)-\frac{h(h-1)}{2}.
$$

$B_0$ 是沿用原分界点、按素数逐行相加得到的上界。[新上界](GoldbachQuotaUniform.lean#L23)为 $K\le B_1$，只需各素数模的主特征检验。Lean 证明了两个极限。

| 比较对象 | 归一化的差 | 极限 |
| --- | --- | --- |
| [候选格数上界](GoldbachQuotaMatch.lean#L73) | $(B_0-B_1)/J$ | $4\log 2$ |
| [表数上界，含行列取整](GoldbachQuotaFinal.lean#L56) | $(B_0/m-B_1/m)/(W/\ell)$ | $32(2C+15)\log 2$ |

因此对任意固定 $0\le a<32(2C+15)\log 2$，有[最终成立的不等式](GoldbachQuotaUniform.lean#L39) $t+aW/\ell\le B_0/m$。这里比较的是两个上界表达式。没有推出真实表数接近其中任意一个上界。由于 $W/\ell=o(W)$，这与原主系数的下界相容。

**为什么有这项扣减？** 按补入数的最小素因子 $p$ 分行。每个 $p\le\sqrt N$ 的倍数至多有 $T+1$ 个。对 $p>2y$，充分大时 $p^3>N$，所以这一行的每格都可唯一写成 $pq$，其中 $q$ 为素数且 $q\ge p$。原来的 $\pi(N/p)$ 还计算了 $P(2y)$ 中所有小于 $p$ 的素数。这些位置不可能出现在这一行。[按行扣除](GoldbachQuotaTriangle.lean#L41)合计恰好 $h(h-1)/2$ 个位置。选择 $2y$ 还有一个原因，在这个位置 $\pi(N/(2y))\sim T$，两种行上界在主项上相等。

将区间 $E=(y,2y]$ 内的素数从按列计数移到按主特征计数一侧，[精确差值](GoldbachQuotaWindow.lean#L39)为

$$
B_0-B_1=\frac{h(h-1)}2+\sum_{p\in E}\pi(N/p)-\#\{p\in E\}(T+1).
$$

这里 $p$ 遍历素数。右侧三项的大小依次除以 $J$ 后趋于 $2$、$4\log 2$ 和 $2$，最后一项带负号。中间一项用素数定理和分部求和对同一区间作[下估计](GoldbachQuotaStrip.lean#L50)与[上估计](GoldbachQuotaUpperStrip.lean#L50)。极限中的两个常数 $2$ 抵消了。

**有限复算。** 固定 $C=0$，用埃氏筛直接计算，逐行扣掉更小的素数，再独立核对差值恒等式。

| $N$ | $B_0$ | $B_1$ | $(B_0-B_1)/J$ |
| ---: | ---: | ---: | ---: |
| $10^4$ | 1,662 | 1,433 | 1.94262 |
| $10^6$ | 83,230 | 71,512 | 2.23660 |
| $10^8$ | 4,920,713 | 4,205,832 | 2.42574 |
| $10^{10}$ | 322,704,750 | 276,123,933 | 2.46967 |
| $10^{12}$ | 22,877,435,351 | 19,593,482,821 | 2.50721 |

这些数值只用来检验算式。该范围内按定义取整的表行数仍为零，没有据此构造满足原题的替换集，也没有据此估计充分大的起点。

## 3. 直接从余类计数估计表数

沿用[初选集](GoldbachFanScreen.lean#L19) $S$，它由 $D$ 及初选参数决定，包含中心区间内的候选素数乘积，排除了与保留素数互补的数，并可按[标签权重](GoldbachFanVote.lean#L15)再筛一次。每个模数标记的标签在 $D$ 中至多占 $N/L^4$ 个数，允许全部不标记。在原题的全部特征检验下，$|A\setminus S|\le684N/L^3$。

对有限个有序模数对 $i=(p,q)$ 选非负权重 $\mu_i$，记模数对集合为 $I$，令 $M=\sum_i\mu_i$。此处 $p,q$ 是 $[1,\sqrt N]$ 内的整数，可以相等，也可以是合数。令

$$
d_q(x)=\#\{d\in D:d\equiv x\pmod q\},\qquad u_q(x)=q d_q(x).
$$

当 $u_q(x)>0$，记 $c_q(x)=\min(1,G/(2u_q(x)))$，否则记为 $1$。对每个格子，计算

$$
\mathcal P(x)=\sum_{i=(p,q)}\mu_i(c_p(x)+c_q(x)),\qquad f(x)=\max(0,1-\mathcal P(x)).
$$

余类越稀疏，留给这个格子的 $f$ 越小。按余类分组，每个非空类在 $D$ 上贡献至多 $G/(2q)$，因此有[总量界](GoldbachQuotaFlow.lean#L57) $\sum_{d\in D}\mathcal P(d)\le MG$。函数 $c_q$ 是有界的模 $q$ 周期函数。用原题全部特征，把它从 $D$ [转移到](GoldbachQuotaFlow.lean#L87) $A$，得到

$$
\sum_{x\in A}\mathcal P(x)\le\sum_{d\in D}\mathcal P(d)+2M\Delta,\qquad \Delta=4N^{1/4}T.
$$

**行与互补对的限制。** 对候选集 $U\subseteq S$ 和所有非负行参数 $\tau_r$，记 $r(x)$ 为最小素因子，$b=\lfloor T+1\rfloor$，$z(x)=\max(0,f(x)-\tau_{r(x)})$。取以下两项的较小值作为 $Q(U)$。

1. [按行限制](GoldbachQuotaRows.lean)给出 $\sum_r\min(b,\sum_{x\in U,\ r(x)=r} f(x))$，行指标遍历所有不超过 $\sqrt N$ 的素数。
2. [按互补对限制](GoldbachQuotaMirror.lean)给出 $b\sum_r\tau_r$ 加上每个无序对 $\{x,N-x\}$ 在 $U$ 内最大的 $z$ 值。没有候选格的对不计，平局只取较小的数，跳过中点 $N/2$。这是因为 $A$ 不能同时取两端，且各行至多用 $b$ 个位置。

对任何 $V\subseteq A\cap U$，[两项均控制](GoldbachQuotaScore.lean) $\sum_{x\in V}f(x)$，并且 $Q(U)\le\sum_{x\in U}f(x)\le |U|$。定义

$$
B_D(U)=684N/L^3+\sum_{d\in D}\mathcal P(d)+2M\Delta+Q(U).
$$

由 $1\le \mathcal P(x)+f(x)$ 得到[直接估计](GoldbachQuotaDirect.lean#L40)，与第 2 节[合并](GoldbachQuotaFinal.lean#L15)即

$$
tm\le K\le \min\{B_1,B_D(S)\}.
$$

使用这条不等式时无需寻找整张平移表，也无需 OpenAI 平方差定理。取 $I=\varnothing$ 可令 $\mathcal P=0$，此时仍能同时利用各行上限和互补对约束。

## 4. 反复筛选的误差从 15 降到趋于 1

沿用[上一版的反复筛选](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/c46ca6a262d5b01aa7bc81c1f67aac173d19a602/research/u4-capacity/lean/SHIFT.md)。每个有序模数对要求有足够多的不同平移对，把一组格子送入 $D$。同时要有同色整表及行列内素因子差为正平方的邻居，标签在 $A$ 上的种类数至多 $L^2\ell$。设当前集合为 $V$，若[符合要求的平移对数](GoldbachShiftCohort.lean#L20)乘以 $pq$ 小于 $G^2$，该格对 $(p,q)$ 检验失败。反复删除失败权重和至少为 1 的格子，记[最终留下的集合](GoldbachShiftCore.lean#L23)为 $R$。

[新估计](GoldbachQuotaResult.lean#L15)用 [OpenAI 平方差证明](QuotaOpenAI.lean)提供所需的幂次节省。记

$$
H=(3\ell+2)N/L^9,\qquad \Omega=\frac{9N^2 H+3N^2\sqrt N}{2G^2}.
$$

则 $2\Delta+\Omega\le 14G/\ell^2$，由此得到

$$
tm\le K\le B_D(R)+M\Omega
\le 684N/L^3+Q(R)+\left(1+\frac{14}{\ell^2}\right)MG.
$$

上一版右端为 $684N/L^3+|R|+15MG$。由于 $Q(R)\le |R|$，在同样的筛选条件下，新式在充分大时不会更差。若 $M\le\ell$，除 $Q(R)$ 外的项总共至多 $(1+698/\ell^2)F$。这个系数相对于误差尺度 $F$，不是统一表数界的主系数。

**证明的关键。** 令 $u=u_p(x)$、$v=u_q(x)$。在一次失败时，设 $j$ 是两次平移都能到达 $D$ 但未形成所需结构的不同平移对数。分离两次平移相同的情形后，[逐格计数](GoldbachQuotaPair.lean#L26)给出

$$
uv\le G^2+e,\qquad e=pqj+3N\sqrt N.
$$

当两项 $c_p,c_q$ 都小于 1 时，$G/u,G/v,uv/G^2$ 的乘积为 1，故三者之和至少为 3。若有一项已等于 1 则结论直接成立。两种情况都得到[逐格不等式](GoldbachQuotaPrice.lean#L43)

$$
1\le c_p(x)+c_q(x)+e/(2G^2).
$$

对固定的一对平移，[按删除顺序计数](GoldbachQuotaWaste.lean#L19)，缺少所需结构的格子总共至多有 $H$ 个。平移对至多有 $9N^2/(pq)$ 个，格子总数至多 $N$。先对平移求和再对格子求和，[额外项合计](GoldbachQuotaBudget.lean)至多 $\Omega$。再按 $\mu_i$ 加权，用上失败权重至少为 1，就能控制被删格子的剩余权重。[渐近估计](GoldbachQuotaScale.lean#L59)将这项与周期函数转移的误差一起吸收。

若标签种数限制在整个 $S$ 上也成立，例如使用常数标签，还有[单向比较](GoldbachQuotaTrack.lean#L18)

$$
\sum_{x\in S\setminus R}f(x)\le M\Omega,\qquad B_D(S)\le B_D(R)+M\Omega.
$$

所以在此条件下，直接计算余类与行、互补对就足以得到至少同样强的上界。删去很多候选格仍可能只删掉很少的剩余权重。

## 5. 还差什么

[充分条件](GoldbachQuotaDirect.lean#L64)给出一条具体路线。若能为所有合格替换统一选到初选参数、模数对权重和非负行参数，使 $B_D(S)\ll_C F$，就能推出官网命题。例如，令 $M\le\ell$ 时，仍要证明 $Q(S)\ll_C F$。当前没有证明总能找到这样的参数。用反复筛选的版本也仍需控制 $Q(R)$。此前大模数平方和的中间区间上界同样没有解决。本版没有证明强哥德巴赫猜想。

## 6. 复核方法

[验证记录](quota-verification.txt) · [主证明链公理报告](quota-axioms.txt) · [外部证明公理报告](quota-openai-axioms.txt) · [内核重放](quota-kernel.txt) · [有限复算结果](quota-checks.json)

- 主证明链含 284 份 Lean 源码。本次对照上一版摘要，复用 262 个已编译模块，严格编译新加的 22 个模块，新增 78 条定理。共检查 1,656 条定理声明的公理依赖。另有 1 个新增的连接文件。22 个新模块与新增连接文件均通过 leanchecker 重放。公理报告只出现 propext、Classical.choice、Quot.sound。
- 外部输入固定到 [openai/math 的平方差证明](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Combinatorics/SquareDifference)，遵循 [Apache 2.0](openai-lean-LICENSE.txt)。沿用上一版的[兼容补丁](shift-openai.patch)，逐一核对 [81 个原文件](shift-openai-sources.txt)，在临时目录重建并核对 [12 份移植源码](shift-openai-build.txt)，复用它们已有的编译产物，重新编译 [ShiftOpenAI](ShiftOpenAI.lean) 与 [QuotaOpenAI](QuotaOpenAI.lean)。
- [有限复算脚本](audit_quota.py)只需 Python 标准库。除表中各项，它还用有理数核对 49,419 组逐格不等式，对两个小型半素数集合枚举满足行限制和互补约束的全部子集，以独立最大值检验 $Q$。小模型中的参数是人为选取的。
- 复核时 Goldbach.tech 的题目状态为开放，题面 SHA-256 为 5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a。284 份主链源码通过了官网命令行的本地语法和导入检查，该项检查未要求给出最终定理。未向官网提交 U4。

在已有 Lean 4.36.0 和已编译 mathlib 提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842 的项目目录运行，使用 Python 3.10 以上和 GNU patch。复核包已含上游源码。使用 GitHub 上的研究目录时，将 proof_dir 改成此目录，将 oai 指向固定提交中的 lean 目录。

~~~bash
proof_dir=/absolute/path/to/Goldbach-Quota
oai="$proof_dir/upstream/lean"
(cd "$proof_dir" && sha256sum --quiet -c quota-SHA256SUMS)
python3 -B "$proof_dir/audit_quota.py" | cmp - "$proof_dir/quota-checks.json"
python3 -B "$proof_dir/verify_quota_openai.py" --source "$oai" --sources-only
python3 -B "$proof_dir/verify_quota_openai.py" --source "$oai" --kernel
~~~

[完整验证脚本](verify_quota_openai.py)从源码重建主链、移植证明和两个连接文件。若只需主链，运行 [verify_quota.py](verify_quota.py) 并加 --kernel，平方差结论在用到它的定理中保留为显式前提。已设置正确的 LEAN_PATH 时可加 --use-lean-path。
