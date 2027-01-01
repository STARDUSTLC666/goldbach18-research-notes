# U4 第二十五版 · 算术张量曲线对 U4 能提供什么

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [无条件的绝对值下界](GoldbachTraceTriangle.lean#L54) · [配对判据](GoldbachTraceRobust.lean#L48) · [剩余命题](GoldbachTraceRemaining.lean#L68) · [复核脚本](verify_trace.py) · [第二十四版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/c7d7ff7f81fb5329715ff7b3a731c35ee2ec5dd5/research/u4-capacity/lean/RARE.md)

**U4 仍开放。** 算术张量曲线的工作与单个狄利克雷特征的和有关。U4 还涉及同一模数下奇特征和偶特征的整体差异。本版验证了两条界限。

- 无条件地，把非主特征的各项都取绝对值再求和，结果会超过 $N^2$ 的任意固定倍数。这种估计无法控制所需的带符号总和。
- 在下述单个特征和估计成立时，若想用大导子奇偶配对对**所有**充分大偶数排除替换，本版提出的配对判据等价于一个很强的二元哥德巴赫表示数下界。允许按 $N$ 自选奇特征和删除少量配对，等价关系仍成立。

本版给出的是必要条件、条件性充分判据和等价归约。没有证明该表示数下界，也没有证明它与 U4 等价。

## 一、原题和文献的接口

固定 $C\ge0$。设 $P_N$ 为小于偶数 $N$ 的素数集，删去 $D\subseteq P_N$，再补入同样多个处于 $[2,N)$ 的合数 $A$。集合 $S=(P_N\setminus D)\cup A$ 不能含有和为 $N$ 的两个元素，包括相等的两个元素。对每个 $1\le q\le\sqrt N$ 和每个模 $q$ 的狄利克雷特征 $\chi$，须有

$$
\left|\sum_{a\in A}\chi(a)-\sum_{p\in D}\chi(p)\right|
\le\sqrt N(\log N)^C .
$$

称这样的 $(D,A)$ 为合格替换。记 $L=\log N$，$\ell=\log L$，$F=N\ell^2/L^3$，$R(N)$ 为 $p+q=N$ 的有序素数表示数。官网 [U4 原命题](GoldbachCertificates.lean#L274) 要求对每个固定 $C$，每个充分大的偶数和每组合格替换，无条件证明 $|D|\ll_C F$。已有的 [表示数上界](GoldbachCertificates.lean#L2949) 给出合格替换必有 $R(N)\ll_C F$。它只控制了原题涉及的一部分删除。

### 我们核对的原文

1. [《算术张量曲线》导读](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/guide/README.md) 所列的[第 VII 篇](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex#L191-L202) 在定理 `thm:cusps` 中主张酉尖点自守表示的完备标准 $L$ 函数零点位于临界线。取 $\mathbb Q$ 上的秩一情形，涵盖本原狄利克雷特征的非平凡零点。非本原特征删去的有限个欧拉因子在开临界带内不产生新零点。
2. [第 I 篇的本原显式公式](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L12079-L12103) 指明在本原狄利克雷情形，局部项为 $\chi(p)^j$，并给出单位高度区间的零点计数界。它说明怎样把单个特征与素数幂权重联系起来。
3. [第 I 篇的扭转检验](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L22712-L22741) 比较加法扭转的均方与乘法扭转的估计。该引理要求系数完全乘法且处处模长为一，还要求解析延拓和增长界。$\Lambda(n)$ 和 $1_A(n)-1_D(n)$ 均不满足这些系数假设。下文直接对实际权重做正交展开。
4. [原仓库的验证说明](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/README.md) 指出稿件的复核阶段不同。[constantterm/gln 的对应声明](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37736) 在所查版本中仍以 `sorry` 结束。本版没有从上述文本导入任何定理或公理。

在先前公开的 Lean 项目里，[U4Zero.from_grh](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/c7d7ff7f81fb5329715ff7b3a731c35ee2ec5dd5/research/u4-capacity/lean/GoldbachZero.lean#L108-L110) 从狄利克雷广义黎曼猜想推出 [PsiBlock.Estimate](GoldbachPsi.lean#L20)。用 $\psi(x,\chi)=\sum_{n\le x}\Lambda(n)\chi(n)$ 表示这个和，估计写成

$$
\exists K>0,\quad |\psi(x,\chi)|\le K\sqrt{x}\,(1+\log(qx))^2
\qquad(x\ge4,\ \chi\bmod q,\ \chi\ne1).
$$

本版将该估计当作**显式前提**使用，前一版项目中的广义黎曼猜想接口没有纳入这次重编译。在所查导读、公式和扭转检验中，没有找到第二至四节所需的带符号配对估计。

## 二、带符号的恒等式和取绝对值的损失

记 $U_N=\{1\le n<N:\gcd(n,N)=1\}$，$\varphi=\varphi(N)$，$M=\sum_{n\in U_N}\Lambda(n)$。对模 $N$ 非主特征写 $e_\chi=|\psi(N,\chi)|^2$。奇特征满足 $\chi(-1)=-1$，给正号。偶特征给负号。对 $N>1$ 有

$$
T=\sum_{\chi\ {\rm odd}} e_\chi-\sum_{\substack{\chi\ {\rm even}\\ \chi\ne1}} e_\chi,\qquad
M^2-T=\varphi\sum_{n\in U_N}\Lambda(n)\Lambda(N-n).
$$

利用 $N-n\equiv -n\bmod N$ 在单位群上做特征正交展开，即得上式。[反射恒等式](GoldbachTraceReflection.lean#L106) 对任意实权重成立。[冯·曼戈尔特特例](GoldbachTraceMangoldt.lean#L48) 把主特征和非主特征分开，避免把主项误算为误差。

若把符号去掉，[Parseval 恒等式](GoldbachTraceParseval.lean) 给出

$$
\sum_{\chi\ne1} e_\chi=\varphi\sum_{n\in U_N}\Lambda(n)^2-M^2.
$$

[对角项估计](GoldbachTraceDiagonal.lean) 用素数定理排除少量素数幂，再对素数项用柯西不等式，得到 $\sum_{U_N}\Lambda^2\ge NL/8$ 且 $M\le 2N$。用先前的欧拉乘积上界有 $N\le36\ell\varphi$。因此对所有充分大的 $N$，

$$
\sum_{\chi\ne1}e_\chi\ \ge\ N^2\left(\frac{L}{288\ell}-4\right).
$$

[TraceTriangle.total](GoldbachTraceTriangle.lean#L54) 在 Lean 中给出任意固定倍数的结论，**不需要 GRH、合格替换或偶数条件**。这排除的是对这条公式逐项取绝对值再相加的做法。它没有排除保留符号的分析方法。

## 三、真正需要比较哪些特征

记 $\tau(N)$ 为约数个数。把模 $N$ 的非主特征按导子 $f_\chi$ 分组，令

$$
H_N=\{\chi\ne1:f_\chi\tau(N)L^8>\varphi(N)\},\qquad
T_H=\sum_{\chi\in H_N,\ \chi\ {\rm odd}}e_\chi-
\sum_{\chi\in H_N,\ \chi\ {\rm even}}e_\chi .
$$

[导子计数](GoldbachTraceConductors.lean) 给出其余非主特征至多 $\varphi/L^8$ 个。[导子范围](GoldbachTraceRange.lean) 证明，对每个固定自然数 $k$，充分大的 $N$ 上所有 $\chi\in H_N$ 都满足 $f_\chi^{k+1}>N^k$。特别地，这些特征的导子超过了原题检测的 $\sqrt N$ 上限。其他约束仍可能间接限制它们。

区分两种局部条件，均只在长度 $N$ 上检验。

- `regular N` 要求 $H_N$ 以外的所有非主特征满足 $|\psi(N,\chi)|\le\sqrt N L^3$。
- `bounded N` 对全部非主特征要求上式。第一节的 `PsiBlock.Estimate` 能对充分大的 $N$ 推出此条件，见 [TraceTail.all_of_psi](GoldbachTraceTail.lean)。

在 `regular N` 下，小导子部分的绝对值总和至多 $\varphi N/L^2$，因此 $|T-T_H|\le\varphi N/L^2$。相应地，[TraceTriangle.no_triangle](GoldbachTraceTriangle.lean#L78) 证明大导子上的无符号总和仍超过任意固定倍数的 $N^2$。

如果有合格替换，已有的表示数上界和素数幂误差给出 $0\le M^2-T\ll_C N^2\ell^2/L$。由此得到一个[无条件二择一结论](GoldbachTraceObstruction.lean)。固定 $\delta>0$，对任何有合格替换的充分大偶数，要么有小导子非主特征违反上述界，要么 $T_H>(1-\delta)N^2$。

### 任意奇特征都能用来做比较

任选奇特征 $\eta$，则 $\chi\mapsto\chi\eta$ 把奇特征一一配到偶特征。把 $H_N$ 以外的能量置零后，[所有差的和](GoldbachTraceTwist.lean#L49) 恰为 $T_H$。在 `bounded N` 下，如果 $N$ 允许合格替换，则对每个这样的 $\eta$ 都有

$$
\#\{\chi\in H_N:\chi\ {\rm odd},\ \chi\eta\in H_N,\
 e_\chi-e_{\chi\eta}>N/4\}>\frac{N}{4L^6}.
$$

[配对计数证明](GoldbachTraceMany.lean#L28) 同时扣除了配到主特征及小导子特征的例外。单有这么多正差不构成矛盾，因为还可能出现许多负差。

## 四、只用大导子配对排除替换要多强

允许再任意删掉一批指标 $E$，满足 $|E|L^7\le\varphi$。定义

$$
P_{\eta,E}=
\sum_{\substack{\chi\in H_N,\ \chi\ {\rm odd}\\
\chi\eta\in H_N,\ \chi\notin E}}
(e_\chi-e_{\chi\eta}),\qquad
\Delta_{\eta,E}=M^2-P_{\eta,E},\qquad
W=\varphi N\ell^2/L .
$$

[TraceTrim.stable](GoldbachTraceTrim.lean#L82) 在 `bounded N` 下给出 $|T_H-P_{\eta,E}|\le5\varphi N/L$，所有允许的 $\eta,E$ 共用这一界。删除任意少量异常配对仍保留了所需精度。

为比较 $\Delta_{\eta,E}$ 与 $R(N)$，需要双向控制加权和 $J=\sum_{n\in U_N}\Lambda(n)\Lambda(N-n)$。一边用[素数幂误差](GoldbachRarePowers.lean)和[渐近估计](GoldbachTraceScale.lean)，另一边在[中央区间](GoldbachTraceCentral.lean)只保留两端均至少为 $\sqrt N$ 的互异素数对。两端小素数和 $N=2p$ 的中点至多贡献 $2\sqrt N+1$ 个有序表示。于是对充分大的 $N$，

$$
J\le R(N)L^2+N/L,\qquad R(N)L^2\le4J+N/L .
$$

合并[两边估计](GoldbachTraceCompare.lean)与配对删除误差，在 `bounded N` 下，[TraceRobust.transfer_pair](GoldbachTraceRobust.lean) 证明对任意实数 $B$，

$$
R(N)\le BF\ \Longrightarrow\ \Delta_{\eta,E}\le(B+7)W,\qquad
\Delta_{\eta,E}\le BW\ \Longrightarrow\ R(N)\le(4B+25)F.
$$

因此，只要所有充分大偶数都满足 `bounded N`，下面两条便[严格等价](GoldbachTraceRobust.lean#L48)。

1. 对每个固定 $B$，每个充分大的偶数都能找到一组允许的 $\eta,E$ 使 $\Delta_{\eta,E}>BW$。
2. 沿全部偶数 $N\to\infty$ 有 $R(N)/F\to\infty$。

在该前提下，第一条足以推出 U4，因为它会直接排除充分大偶数的**一切**合格替换。[不删配对时的相应结论](GoldbachTraceCriterion.lean) 只需 `regular N`。这一分析解释了为什么即便选择最有利的扭转，直接要求每个偶数有足够大的差额仍然很强。本版没有证明这两条中的任何一条成立。

## 五、实际还缺的 U4 证明

原题允许有小规模替换。记

$$
D_{\rm free}=\{d\in D:N-d\text{ 不是素数且 }N-d\notin A\}.
$$

这些被删除的素数即使一起放回，也不会在新集合中产生和为 $N$ 的元素对。[先前的证明](GoldbachCertificates.lean#L2938) 已对 $D\setminus D_{\rm free}$ 得到目标上界。剩下要证明的是 $|D_{\rm free}|\ll_C F$。

[TraceRemaining.exact_remaining](GoldbachTraceRemaining.lean#L68) 证明了与原题等价的范围限制。对每个固定 $C\ge0$ 和 $B>0$，只需在以下两类充分大偶数上为所有合格替换证明 $|D_{\rm free}|\ll_{C,B} F$。

- 有非主特征违反 `bounded N`。
- 满足 `bounded N` 且 $T_H>3N^2/4$，每个奇扭转都满足第三节的配对数量下界，而且所有允许的 $\eta,E$ 都有 $\Delta_{\eta,E}\le BW$。

从这项限制反推 U4 时，用 $R(N)\le B_C F$ 即可取 $B=B_C+7$。[TraceRemaining.exact_of_psi](GoldbachTraceRemaining.lean#L72) 在 `PsiBlock.Estimate` 前提下去掉第一类。**第二类的删除上界仍然没有证明**。下一步值得直接研究这批可放回的素数和新增合数 $A$ 的关系，保留原题逐模的替换检验，避免先要求所有偶数的表示数下界。

## 六、复核范围与运行方法

19 个新增 Lean 模块，81 条新增定理。连同 5 个已公开的依赖模块，共从源文件编译 24 个模块，核对 348 条定理声明。新增定理数按 Lean 声明计，含辅助引理。`TraceTriangle.phi_product` 的乘积展开沿用旧版 [ClassParameters.totient](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/c7d7ff7f81fb5329715ff7b3a731c35ee2ec5dd5/research/u4-capacity/lean/GoldbachSlices.lean#L247) 的论证。

- [编译记录](trace-verification.txt) · [内核重放记录](trace-kernel.txt) · [逐条公理报告](trace-axioms.txt) · [校验和](trace-SHA256SUMS)
- [有限核对脚本](audit_trace.py) · [运行结果](trace-checks.json) · [重编译脚本](verify_trace.py)

使用 Lean 4.36.0，mathlib 版本 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，Python 3.10 或更新版本。准备好该版本的 mathlib 及其编译缓存，在含有相应 `lake-manifest.json` 的 Lean 项目目录运行以下命令。将第一行的路径指向本包中 `TRACE.md` 所在目录。

~~~bash
proof_dir=/absolute/path/to/Goldbach-Trace
(cd "$proof_dir" && sha256sum -c trace-SHA256SUMS)
python3 -B "$proof_dir/audit_trace.py"
python3 -B "$proof_dir/verify_trace.py" --kernel
~~~

已配置好 `lean`、`leanchecker` 和 `LEAN_PATH` 的环境可以给最后一条命令加 `--use-lean-path`。脚本在新的临时目录中从头编译，打开警告即错误，并核对逐条公理报告。`--kernel` 额外对全部 19 个新增模块执行 `leanchecker -v`。本次记录分别取自干净重编译和对同一批源文件编译产物的内核重放。公理清单只含 `propext`、`Classical.choice`、`Quot.sound`。条件性结论的前提仍然保留在定理类型中。

独立 Python 脚本枚举 $2,4,\ldots,200$ 上的 4,081 个特征，用整数存储相位，浮点计算变换。对三组权重各核对 100 次反射恒等式与 Parseval 恒等式。对 2,040 个奇扭转，采用原导子分界与辅助分界 $f_\chi^2>N$ 各检查一次配对和删项恒等式。辅助分界只用于在小样本中覆盖两组非空的情形，有限核对没有验证渐近断言。

2027 年 1 月 1 日 UTC 使用 Goldbach CLI 2.17.0 核对原题，题面 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`，状态为 `open`，分题入口为 `cuts_closed`。24 份源码通过了 CLI 本地源码检查，检查时没有要求它们提供原题证明。本版未向网站预检或提交整题。
