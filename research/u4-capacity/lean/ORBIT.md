# U4 第二十七版 · 奇特征平方和在多大模数上可控

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [已证上界](GoldbachOrbitCriterion.lean#L27) · [单个素数模数的等价判据](GoldbachOrbitCriterion.lean#L104) · [复核脚本](verify_orbit.py) · [第二十六版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/aa40422bd658c636c4d5d8d01ec1b76791445ea2/research/u4-capacity/lean/SIGNAL.md)

**U4 仍开放。** 这次证明了原题检验量的平方和上界，适用于所有满足 $\varphi(q)\log N\le N$ 的正模数 $q$。要推出 U4，只需对每组合格替换，在较大的区间 $[N/(2\log\log N),N/\log\log N]$ 里找到**一个**满足同阶上界的素数 $q$。尚未证明这样的 $q$ 一定存在。以下结果不假设广义黎曼猜想。

## 1. 原题与已证范围

令 $N$ 为偶数，$P_N$ 为小于 $N$ 的素数集。从 $P_N$ 中删去 $D$，加入同样多个属于 $[2,N)$ 的合数 $A$，要求新集合 $(P_N\setminus D)\cup A$ 没有两个元素之和等于 $N$，也禁止两个元素相同的情况。记

$$
K=|D|=|A|,\qquad L=\log N,\qquad \ell=\log L,\qquad
G=\frac{N\ell}{L^3},\qquad F=\ell G.
$$

对模 $q$ 的狄利克雷特征 $\chi$，记

$$
T_\chi(X)=\sum_{x\in X}\chi(x),\qquad W_\chi=T_\chi(A)-T_\chi(D).
$$

给定固定的 $C\ge0$，若上述替换对所有 $1\le q\le\sqrt N$ 及所有模 $q$ 的特征都满足 $|W_\chi|\le \sqrt N L^C$，就称它合格。[官网题面的逐字副本](GoldbachCertificates.lean#L274) 要求对充分大的每个偶数及其每组合格替换证明 $K\ll_C F$。目前对 $K$ 的一般上界仍是 $O_C(LG)$，还差因子 $L/\ell$。

考虑非负量

$$
E_q=2\sum_{\substack{\chi\bmod q\\\chi(-1)=-1}} |W_\chi|^2 .
$$

对素数 $q>2$，$E_q/(q-1)$ 就是奇特征上的均方。以下结论的常数和起点都只依赖 $C$。令 $c_C=6\cdot2097152\,(2(C+264)+12)$，$\kappa_C=32c_C+30$，$R_C=144\kappa_C+3$。

| 范围 | 结论 | Lean |
| --- | --- | --- |
| 任意正模数，$\varphi(q)L\le N$ | $E_q\le146\kappa_C NG$ | [unconditional](GoldbachOrbitCriterion.lean#L27) |
| 任意素数 $q$ | $\lvert E_q-2(q-1)K\rvert\le R_C NG$ | [prime](GoldbachOrbitEnergy.lean#L48) |
| $N/(2\ell)\le q\le N/\ell$ 中任一素数，且 $E_q\le BNG$ | $K\le2(B+R_C)F$ | [recover](GoldbachOrbitCriterion.lean#L38) |
| 每次能在上行区间找到一个素数使 $E_q\le B_C NG$ | 与 U4 等价，仍待证 | [exact_single](GoldbachOrbitCriterion.lean#L104) |

[区间存在性](GoldbachOrbitBand.lean#L18) 使用伯特兰定理。对充分大的 $N$，取 $t=L$ 或 $t=\ell$，区间 $[N/(2t),N/t]$ 内都有大于 $\sqrt N$ 的素数。这些素数模数的所有奇特征都是[本原特征](GoldbachOrbitOdd.lean#L18)，导子全部超过题目的检验范围。较小区间内**每个**素数都满足第一行。较大区间中，缺少的是带上界的选择。

第三行可以直接算出。设 $q$ 满足该行条件，则 $q-1\ge q/2\ge N/(4\ell)$。由第二行，

$$
2(q-1)K\le E_q+R_C NG\le (B+R_C)NG,
\qquad K\le 2(B+R_C)\ell G.
$$

反过来，若有 $K\le B_C F$，第二行立即给出较大区间中所有素数的同阶上界。[exact_every](GoldbachOrbitCriterion.lean#L107) 还允许所有满足 $\varphi(q)\ell\le N$ 的模数和任意单位相位。这里的“一个”允许 $q$ 随 $N,D,A$ 改变，常数 $B_C$ 必须统一。

## 2. 平方和为什么有这么大的主项

对任意函数 $w\colon\mathbb N\to\mathbb C$，满足每个 $x$ 都有 $|w(x)|=1$。把 $T_\chi(X)$ 换为 $\sum_{x\in X}w(x)\chi(x)$，对应的平方和记作 $E_q(w)$。$w=1$ 时[恢复原题检验量](GoldbachOrbitSquare.lean)。设 $X_q=\{x\in X:(x,q)=1\}$。对每个正模数，已证明

$$
\left|E_q(w)-\varphi(q)\big(|D_q|+|A_q|\big)\right|
\le 144\kappa_C NG.
$$

[证明](GoldbachOrbitEnergy.lean#L16) 的关键在于控制非对角项。对与 $q$ 互素的 $p$，奇特征的[正交公式](GoldbachOrbitOdd.lean) 给出

$$
2\sum_{\chi\ {\rm odd}}\overline{\chi(p)}\chi(x)
=\varphi(q)\big(\mathbf 1_{p\equiv x\bmod q}-\mathbf 1_{p\equiv -x\bmod q}\big).
$$

第一项里 $x=p$ 贡献 $\varphi(q)$，因为 $\overline{w(p)}w(p)=1$。第二项里即使 $x=p$ 也可能有贡献，已计入误差。若 $q$ 为素数，每一列至多漏掉 $\lfloor N/q\rfloor$ 个非单位，乘回 $\varphi(q)$ 后[损失至多 $N$](GoldbachOrbitMultiples.lean)。这给出表中第二行。任意调节相位都不能消去对角主项。

对较小模数，[已有的一般估计](GoldbachOrbitSieve.lean) $K\le\kappa_C LG$ 就足以给出第一行。对较大区间，代入同一个一般估计仍会多出 $L/\ell$。**进一步压小非对角误差，单独看不能解决这个缺口。**

## 3. 如何把四种配对都控制住

令 $\rho(t)=t/\varphi(t)$。对 $U,V$ 各自任取 $D$ 或 $A$ 的子集，定义 $J_q(U,V)$ 为满足下列条件的 $(x,p)\in U\times V$ 的个数，每对至多计一次。

$$
(p\ne x\ \text{且}\ p\equiv x\pmod q)\qquad\text{或}\qquad q\mid p+x.
$$

[统一计数定理](GoldbachOrbitAverage.lean#L47) 为 $\varphi(q)J_q(U,V)\le36\kappa_C NG$。把 $U,V$ 分别取成 $D,A$，正好得到[平方展开](GoldbachOrbitSquare.lean)中的四项。证明也允许 $V=P_N$，供混合和使用。

1. [定位步长](GoldbachOrbitCount.lean)。每对有正步长 $t=jq$，$1\le j\le\lfloor 2N/q\rfloor$，且 $p$ 属于 $x+t,x-t,t-x$ 三者之一。
2. [排除小素因子](GoldbachOrbitDiscard.lean)。两列中各有至多 $2G$ 个含小素因子的元素。这里取 $z=\lfloor\exp(L/512)\rfloor^{16}$，小素数指不超过 $z$ 的素数。对于固定步长，第二列每个例外至多对应三个 $x$。
3. [两类筛](GoldbachOrbitSieve.lean#L67)。除去例外，$x$ 需同时避开 $0$ 和 $t$，或同时避开 $0$ 和 $-t$，按每个小奇素数取模。模 2 只排除 0。两类重合的素数都整除 $2t$，故[欧拉因子的代价](GoldbachOrbitRules.lean) 至多 $2\rho(t)$。沿用此前的[筛上界](GoldbachFreeSieve.lean)，每个正步长最多有 $\kappa_C G\rho(t)$ 个可能的 $x$，包含例外。
4. [按所有步长求和](GoldbachOrbitEuler.lean#L43)。由 $\rho(jq)\le\rho(j)\rho(q)$ 及 $\sum_{j\le H}\rho(j)\le6H$ 得

$$
\varphi(q)\sum_{1\le j\le\lfloor 2N/q\rfloor}\rho(jq)\le12N.
$$

乘上每个 $x$ 的三个可能搭档便得到计数定理。这里不要求 $q\mid N$，求和也没有再引入 $\log\log N$ 因子。

## 4. 上一版的混合和推进到了哪里

固定 $m\mid N$、模 $N$ 的任一特征 $\xi$，令 $T$ 为模 $m$ 全体特征提升到模 $N$ 后统一乘上 $\xi$ 得到的集合。对 $\sigma=\pm1$，取与上一版相同的符号方向

$$
B_\sigma(T)=\frac{2}{\varphi(N)}
\sum_{\substack{\chi\in T,\ \chi(-1)=\sigma\\ {\rm cond}(\chi)>\sqrt N}}
\operatorname{Re}\big(\overline{T_\chi(P_N)}\,(T_\chi(D)-T_\chi(A))\big).
$$

[OrbitUniform.estimate](GoldbachOrbitUniform.lean#L54) 给出

$$
\left|B_\sigma(T)-\frac{\varphi(m)}{\varphi(N)}K\right|
\le R_C\,\rho(N)G \le 36R_C F.
$$

因此，只要 $\varphi(m)L\le N$ 或 $\varphi(m)L\le\varphi(N)\ell$，就有 [$|B_\sigma(T)|\ll_C F$](GoldbachOrbitTarget.lean)。同一 $m$ 下，任意两个平移和任意两种奇偶性的结果之差至多 $2R_C\rho(N)G$。这些结论只针对上述结构的特征族。取 $m=N$ 时主项恢复为 $K$，无法由此推出全体特征的目标上界。

另一个[等价判据](GoldbachOrbitRemaining.lean#L90) 用辅助素数模数和任意一组单位相位下的单侧混合和。[平方和判据](GoldbachOrbitCriterion.lean#L104) 直接使用原题检验量，不需要另选相位或控制带符号的乘积。

## 5. 有限检查和复核方法

[独立脚本](audit_orbit.py) 枚举 $N=4,6,\ldots,16$ 的 4,269 个等基数候选集合。312 个集合没有和为 $N$ 的元素对，其中 310 个通过 $C=0$ 检验。对 312 个集合逐一核对特征族的完整投影及扣除低导子项后的投影，共 23,040 次。另做 14,448 次模数和相位检查，把特征和结果与直接按余数分组的结果对照。

[记录](orbit-checks.json) 还包括 $N=128$，$D=\{5,19,23,31,61\}$，$A=\{9,33,35,51,63\}$。例如 $q=53$ 时没有非对角配对，$E_q=520$。$q=41$ 时有 4 对，$E_q=560$，对角项为 400。脚本用整数相位枚举并做浮点核对。这些例子只检验有限恒等式。

本版新增 22 个 Lean 模块、94 条定理，含辅助引理。加上 105 个依赖模块，共核对 1,084 条定理声明，只出现 `propext`、`Classical.choice`、`Quot.sound`。本地分阶段从源码编译，使用预编译的 mathlib，另对全部新增模块做内核重放。

使用 Python 3.10 或以上、Lean 4.36.0 和 mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在含对应 `lake-manifest.json` 且已编译 mathlib 的项目目录运行，把第一行改为含 `ORBIT.md` 的解压目录或仓库中的 `lean` 目录。

~~~bash
proof_dir=/absolute/path/to/Goldbach-Orbit
(cd "$proof_dir" && sha256sum -c orbit-SHA256SUMS)
python3 -B "$proof_dir/audit_orbit.py"
python3 -B "$proof_dir/verify_orbit.py" --kernel
~~~

已自行配置好 `lean`、`leanchecker` 和 `LEAN_PATH` 时可以加 `--use-lean-path`。验证脚本从空临时目录开始编译，并核对题面摘要、全部定理的公理依赖和文件校验值。

[编译结果](orbit-verification.txt) · [内核重放](orbit-kernel.txt) · [逐条公理报告](orbit-axioms.txt) · [校验和](orbit-SHA256SUMS)

2027 年 1 月 1 日 UTC 复核官网题面 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。127 个源码文件通过官方 CLI 的本地语法与导入检查，该检查没有要求出现原题最终证明。题目状态为 `open`，分题入口为 `cuts_closed`。未向 Goldbach.tech 发起整题预检或提交。
