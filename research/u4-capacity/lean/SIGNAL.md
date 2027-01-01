# U4 第二十六版 · 用大导子特征辨认可放回的素数

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [误判上界](GoldbachSignalReadout.lean#L40) · [混合和](GoldbachSignalCross.lean#L56) · [等价判据](GoldbachSignalRemaining.lean) · [复核脚本](verify_signal.py) · [第二十五版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/72d606e647c9db3c7338373a6edfefd526b4efac/research/u4-capacity/lean/TRACE.md)

**U4 仍开放。** 本版无条件证明，只用模 $N$、导子大于 $\sqrt N$ 的偶特征，就能在极少例外之外辨认出哪些被删素数可以放回。只用奇特征也成立。把这个判别求和，可以把 U4 等价地写成一个单侧混合和上界。**还缺这个上界的证明。**

[第二十五版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/72d606e647c9db3c7338373a6edfefd526b4efac/research/u4-capacity/lean/TRACE.md) 研究素数幂权重本身，发现一种足以排除全部替换的判据要求很强的素数表示数下界。本版把删除和新增的差额也放入求和，使用原题的全部小模数检验。以下 Lean 定理均不要求 GRH，也不依赖《算术张量曲线》的主张。

## 1. 原题与换入换出的位置

记 $P_N$ 为小于偶数 $N$ 的全部素数。删去 $D\subseteq P_N$，换入同样多个属于 $[2,N)$ 的合数 $A$，要求 $(P_N\setminus D)\cup A$ 中没有和为 $N$ 的两个元素，包括相同元素。写

$$
L=\log N,\quad \ell=\log L,\quad F=N\ell^2/L^3,\qquad
T_\chi(X)=\sum_{x\in X}\chi(x),\quad W_\chi=T_\chi(D)-T_\chi(A).
$$

另要求对所有 $1\le q\le\sqrt N$ 和所有模 $q$ 的狄利克雷特征有 $|W_\chi|\le\sqrt N L^C$。以下称这种替换合格。对每个固定 $C\ge0$，[原题](GoldbachCertificates.lean#L274) 要求对所有充分大的偶数和每组合格替换证明 $|D|\ll_C F$。

把可以放回的素数记为

$$
D_0=\{p\in D:N-p\text{ 不是素数且 }N-p\notin A\}.
$$

即使同时放回这些素数，仍没有两个数之和等于 $N$。放回后等基数与特征和约束未必成立。[此前已证明](GoldbachCertificates.lean#L2938) $|D\setminus D_0|\ll_C F$，所以只需研究 $D_0$。

## 2. 只取一种奇偶性时，能读出什么

令 $U_N=\{1\le x<N:\gcd(x,N)=1\}$，$\varphi=|U_N|$，$s(x)=1_D(x)-1_A(x)$。偶特征取 $\sigma=+1$，奇特征取 $\sigma=-1$。以下 $\chi$ 均为模 $N$ 的特征，$f_\chi$ 为其导子。定义

$$
Z_\sigma(x)=\frac{2}{\varphi}
\sum_{\substack{\chi(-1)=\sigma\\ f_\chi>\sqrt N}}
\operatorname{Re}\left(\overline{\chi(x)}W_\chi\right).
$$

Lean 的 `output` 保留了因子 $\varphi$，参数 `false` 选偶特征，`true` 选奇特征。[完整正交公式](GoldbachSignalProject.lean) 说明，若把导子限制拿掉，对 $x\in U_N$ 恰得到 $s(x)+\sigma s(N-x)$。现在只考察

$$
Q_N=\{p\in P_N\cap U_N:N-p\text{ 不是素数}\}.
$$

若 $p\in Q_N$ 且 $N-p\in A$，必有 $p\in D$，否则新集合里已有一对和为 $N$ 的数。因此[完整正交公式在这批素数上只有三种情况](GoldbachSignalFree.lean)。

| $p\in Q_N$ 的情形 | 全部偶特征 | 全部奇特征 |
| --- | ---: | ---: |
| 没有删除 $p$ | 0 | 0 |
| 删除 $p$ 后可以放回 | 1 | 1 |
| 删除 $p$ 且换入 $N-p$ | 0 | 2 |

定义预测集 $\widehat D_\sigma=\{p\in Q_N:|Z_\sigma(p)-1|<1/2\}$。[SignalReadout.recover](GoldbachSignalReadout.lean#L40) 证明对每个固定自然数 $j$，所有充分大的 $N$ 上两种选择分别满足

$$
|\widehat D_\sigma\mathbin{\triangle}D_0|\le5N/L^j.
$$

左侧为漏掉和误选的总数，含与 $N$ 不互素的被删素数。取 $j=4$，误判上界已是 $o(F)$。这控制的是**识别误差**，还不能限制命中的数目。

### 为什么能丢掉小导子的部分

原题检验模 $q\le\sqrt N$ 的特征。把模 $N$ 的低导子特征换成其本原特征时，和 $N$ 不互素的位置不能直接忽略。[SignalLift.small](GoldbachSignalLift.lean) 用主特征检验限制小素因子的倍数，对大素因子的倍数直接计数，得到

$$
f_\chi\le\sqrt N\quad\Longrightarrow\quad
|W_\chi|\le7\sqrt N L^{\lceil C\rceil+1}.
$$

每个导子 $d\mid N$ 至多对应 $d$ 个特征。设 $\tau(N)$ 为约数个数，检验范围里至多有 $\sqrt N\tau(N)$ 个特征，含主特征。由约数矩和 $N\le\varphi\tau(N)$，[SignalBudget.energy](GoldbachSignalBudget.lean) 对任意固定 $k$ 给出

$$
L^k\sum_{f_\chi\le\sqrt N}|W_\chi|^2\le\varphi N.
$$

令 $k=2j$，对任意绝对值不超过一的实权重用 Parseval 公式和柯西不等式，再按误差符号选取权重。[SignalDecode.total](GoldbachSignalDecode.lean#L46) 得到

$$
\sum_{x\in U_N}|Z_\sigma(x)-s(x)-\sigma s(N-x)|\le2N/L^j .
$$

在 $Q_N$ 上误判一次至少消耗 $1/2$ 的误差，另外至多 $2\log N$ 个被删素数整除 $N$。这给出上面的常数 5。所有充分大条件都可依赖 $C,j$，均与具体替换无关。

## 3. 可以直接对照原题的单侧判据

对任意集合 $X\subseteq[1,N)$ 定义混合和

$$
B_\sigma(X)=\frac{2}{\varphi}
\sum_{\substack{\chi(-1)=\sigma\\ f_\chi>\sqrt N}}
\operatorname{Re}\!\left(\overline{T_\chi(X)}\,W_\chi\right).
$$

在 $X\subseteq U_N$ 时，这正是 $\sum_{x\in X} Z_\sigma(x)$。取偶特征，对于**任意** $X\subseteq Q_N$，包括根据替换选取的子集，[SignalCross.uniform](GoldbachSignalCross.lean#L56) 给出

$$
\left|B_+(X)-|X\cap D_0|\right|\le2N/L^j.
$$

特别地，[SignalCross.read_free](GoldbachSignalCross.lean#L69) 得到 $\left|B_+(Q_N)-|D_0|\right|\le3N/L^j$，这里已算入与 $N$ 不互素的素数。

还可以直接取 $X=P_N$。当 $p\in P_N\cap U_N$ 时，$s(p)=1_D(p)$。补数位置的正项来自 $N-p\in D$，负项来自 $N-p\in A$。前者对应被删的一个素数对成员，后者迫使 $p$ 被删。两种计数都至多为 $|D\setminus D_0|$。[SignalPrime.compare](GoldbachSignalPrime.lean) 和 [SignalEstimate.uniform](GoldbachSignalEstimate.lean#L37) 对两种奇偶性分别给出

$$
\left|B_\sigma(P_N)-|D|\right|
\le |D\setminus D_0|+3N/L^j.
$$

取 $j=4$ 并用已有的删除上界。以下各项分别与官网的完整 U4 命题等价，常数只允许依赖 $C$，结论须覆盖所有充分大的偶数和每组合格替换。

| 尚待证明的单侧上界 | 双向证明 |
| --- | --- |
| $B_+(Q_N)\le K_C F$ | [exact_pool](GoldbachSignalRemaining.lean#L28) |
| 固定用偶特征或固定用奇特征，$B_\sigma(P_N)\le K_C F$ | [exact_parity](GoldbachSignalRemaining.lean#L82) |
| 每次可选两种里较小的一种，$\min(B_+(P_N),B_-(P_N))\le K_C F$ | [exact_select](GoldbachSignalRemaining.lean#L79) |

这里的乘积保留了原素数和与替换差额之间的相位信息。右边各个 Lean 定理证明了等价关系，**没有证明左边的上界**。特别地，能把误差变得任意小并不自动控制混合和。可进一步研究大导子上两者何时会持续同向，并利用新增项必须是合数的限制。

## 4. 有限核对

复用此前的例子 $N=128$，$D=\{5,19,23,31,61\}$，$A=\{9,33,35,51,63\}$。这是 $C=0$ 的合格替换。可以放回的是 5 和 23。仅用导子大于 $\sqrt{128}$ 的偶特征或奇特征，阈值判别均正确选出这两个数。此例 $B_+(Q_N)=2$，而 $B_+(P_N)=7.875$，$B_-(P_N)=1.625$。小样本中各和可以不同。

[独立脚本](audit_signal.py) 枚举 $4,6,\ldots,16$ 上与原素数集等基数的全部 4,269 个候选集合，312 个不含和为 $N$ 的元素对，其中 310 个满足 $C=0$ 的特征检验。脚本对 312 个集合都检查了完整正交公式、误判位置的包含关系和混合和公式，包括 4,672 个按奇偶性分别计数的单位位置和 2,496 个混合和。[记录](signal-checks.json) 使用整数相位和浮点变换，未检验渐近断言。

## 5. 复核

11 个新增模块，51 条新增 Lean 定理，含辅助引理。连同 7 个旧版依赖，共重编译 18 个模块，核对 243 条定理声明。`SignalLift` 沿用早期 `GoldbachEdge` 关于本原特征与非单位的论证，并改为直接处理实指数 $C$。复核只需本包、Python 3.10 或更新版本、Lean 4.36.0 和 mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在含对应 `lake-manifest.json` 且已编译 mathlib 的 Lean 项目目录运行，第一行指向解压后含有 `SIGNAL.md` 的目录。

~~~bash
proof_dir=/absolute/path/to/Goldbach-Signal
(cd "$proof_dir" && sha256sum -c signal-SHA256SUMS)
python3 -B "$proof_dir/audit_signal.py"
python3 -B "$proof_dir/verify_signal.py" --kernel
~~~

已配置好 `lean`、`leanchecker` 和 `LEAN_PATH` 的环境可以加 `--use-lean-path`。脚本从空临时目录开始编译，核对题面摘要、源码和逐条公理报告。`--kernel` 额外重放全部新增模块。本次记录分别取自无缓存的本地模块重编译和同一批源码的内核重放，mathlib 使用预编译缓存。

[编译结果](signal-verification.txt) · [内核重放](signal-kernel.txt) · [公理报告](signal-axioms.txt) · [校验和](signal-SHA256SUMS)

2027 年 1 月 1 日 UTC 核对 Goldbach.tech 题面 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。18 份 Lean 源码通过官方 CLI 的本地源码检查，未要求文件中含原题证明。题目状态为 `open`，分题入口为 `cuts_closed`。没有向官网预检或提交整题。
