# U4 第二十九版 · 固定圆弧上的交叉和与矩阵秩

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [交叉和均方估计](GoldbachWavePair.lean#L47) · [同时控制三个误差](GoldbachWaveTail.lean#L20) · [固定圆弧上的双边估计](GoldbachWaveTarget.lean#L26) · [秩的等价判据](GoldbachWaveRemaining.lean#L49)

**U4 仍开放。** [上一版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/bedeee518d307960653989109d9d3a96337b7b12/research/u4-capacity/lean/ARC.md) 控制了半径随 $N$ 缩小的圆弧。本版可以把半径固定下来。对完整的替换集合，已将交叉和以及平方和偏离主项的误差控制到目标量级，所用的平均只涉及圆心。对每个指定圆心，另有一条允许任意复系数的双边估计，需要先剔除一批已控制的列。全体平方和中的对角主项仍未得到所需上界。下述证明均不假设广义黎曼猜想。

## 1. 问题与量级

记 $P_N$ 为小于偶数 $N$ 的素数集。删去 $D\subseteq P_N$，换入同样多个属于 $[2,N)$ 的合数，组成集合 $A$。要求 $(P_N\setminus D)\cup A$ 中没有和为 $N$ 的两个数，也禁止两个数相等的情形。对狄利克雷特征 $\chi$ 记

$$
T_\chi(X)=\sum_{x\in X}\chi(x),\qquad W_\chi=T_\chi(A)-T_\chi(D).
$$

固定 $C\ge0$，要求对每个 $1\le q\le\sqrt N$ 的每个模 $q$ 特征都有 $|W_\chi|\le\sqrt N(\log N)^C$。满足所有条件的替换称为合格替换。以下均取充分大的 $N$。写

$$
K=|D|=|A|,\quad L=\log N,\quad\ell=\log L,\quad
G=N\ell/L^3,\quad F=\ell G,\quad R=NG=N^2\ell/L^3.
$$

[官网题面](GoldbachCertificates.lean#L274) 要求 $K\ll_C F$。对 $|z|=1$，定义闭圆弧和平方和

$$
B_q(z,\delta)=\{\chi\bmod q:\chi(-1)=-1,\ |\chi(2)-z|\le\delta\},\qquad
E_q(z,\delta)=2\sum_{\chi\in B_q(z,\delta)}|W_\chi|^2.
$$

这里半径是复平面中的直线距离。[第二十八版](GoldbachArcRemaining.lean#L69) 已证明，只要能为每组合格替换选出一个素数 $q\in I_N=[N/(2\ell),N/\ell]$ 和一个圆心，使 $E_q(z,1/100)\ll_C R$，就可完成 U4。

## 2. 不删列时，能把哪些量控制到目标量级

任取奇数 $\sqrt N<q\le N$，包含合数。令 $h=\varphi(q)$，从任意单位复数 $z$ 开始，取 $z_t=z\exp(2\pi i t/h)$，$0\le t<h$。半径 $\delta$ 可任取，在这 $h$ 次旋转中保持不变。记 $B_t=B_q(z_t,\delta)$，$b_t=|B_t|$。

各自任取 $X,Y$，每个集合可以是 $D$ 或 $A$ 的任意子集，允许两者取自同一侧。定义

$$
P_t(X,Y)=2\sum_{\chi\in B_t}\overline{T_\chi(Y)}T_\chi(X)-2b_t|X\cap Y|.
$$

[WavePair.main](GoldbachWavePair.lean#L47) 证明了

$$
\boxed{\frac1h\sum_{t=0}^{h-1}|P_t(X,Y)|^2\le V_C R^2.}
$$

常数 $V_C$ 与 $q,z,\delta,X,Y$ 无关。不要求子集自己满足官网检验。$X,Y$ 在取平均之前选定。交叉项保留复数值，估计同时控制实部与虚部。

取 $X,Y$ 分别来自新增和删除两侧，因素数与合数不相交，主项严格消失。取 $X=Y$ 则主项是 $2b_t|X|$。由[平方展开](GoldbachWaveSquares.lean#L27) 和[联合均方估计](GoldbachWaveSquares.lean#L65)，记

$$
J_t=|P_t(A,A)|^2+|P_t(D,D)|^2+|P_t(A,D)|^2+|P_t(D,A)|^2,
\qquad \frac1h\sum_t J_t\le 4V_C R^2.
$$

对任意 $\lambda>0$，除了至多 $4V_C h/\lambda^2$ 个旋转位置，其余位置[同时满足](GoldbachWaveTail.lean#L33)

$$
\begin{aligned}
|E_q(z_t,\delta)-4b_t K|&\le2\lambda R,\\
\left|2\sum_{\chi\in B_t}(|T_\chi(A)|^2-|T_\chi(D)|^2)\right|&\le2\lambda R,\\
\left|2\sum_{\chi\in B_t}\overline{T_\chi(D)}T_\chi(A)\right|&\le\lambda R .
\end{aligned}
$$

例如取 $\lambda=4\sqrt{V_C}$，至少四分之三的位置同时满足三式。例外名单可以随输入、模数、半径及起始圆心改变。上式没有给出每一个圆心处的同一误差界。

### 为什么可以用闭圆弧

每个 $\chi(2)$ 是 $h$ 次单位根。对任意复权重 $w_\chi$，把各旋转位置的权重和看成模 $h$ 的函数 $f(t)$。设 $g(t)$ 为同一圆弧是否含 $1$ 的指示函数。用正号定义离散傅里叶变换。[平移公式](GoldbachWaveSector.lean) 给出

$$
\widehat f(k)=\widehat g(k)\sum_{\chi\ {\rm odd}}w_\chi\chi(2)^k.
$$

- **低频。** 取 $w_\chi=2(\overline{T_\chi(Y)}T_\chi(X)-|X\cap Y|)$。零频用[同余碰撞估计](GoldbachWaveDiagonal.lean#L30)和[非单位元损失](GoldbachWaveUnits.lean)。当 $1\le j\le L/16$ 时，运用 $2^jx\equiv\pm y\pmod q$ 的[配对计数](GoldbachArcCount.lean#L69)。常数项的非零次幂和严格为零。交换两侧得到共轭权重的同一估计。[WaveBudget.moments](GoldbachWaveBudget.lean) 控制了所需低频。
- **高频。** 取 $m=\lceil16h/L\rceil$。若 $k$ 与零的循环距离大于 $L/16$，则 $m|\exp(2\pi i k/h)-1|\ge4$。此时 $\sum_{s=0}^{m-1}|\exp(2\pi i ks/h)-1|^2\ge m$。用 [Parseval 恒等式](GoldbachWaveFourier.lean) 可把高频贡献控制在短距离差分 $f(t-s)-f(t)$ 的均方以内。见 [WaveSplit.estimate](GoldbachWaveSplit.lean)。
- **边界。** 对 $s<m$，若某个特征进出圆弧，则沿旋转路径必有一次经过边界。单位圆与边界圆至多相交于两点。发生变化的特征均落在这两点附近半径 $128/L$ 的圆弧内。[边界引理](GoldbachWaveBoundary.lean) 保留了等号情形。两侧分别用[子集短弧上界](GoldbachWaveMass.lean)，再控制[权重绝对值之和](GoldbachWaveLocal.lean)，得到 $O_C(R)$ 的差分上界。

在 Lean 中 $V_C$ 是 [WavePair.error](GoldbachWavePair.lean#L15)，具体为 $2(p_C^2+4r_C^2)$，其中 $p_C$ 和 $r_C$ 分别是 [WaveBudget.price](GoldbachWaveBudget.lean) 和 [WaveLocal.cost](GoldbachWaveLocal.lean)。每个误差常数均按证明所需取值，未做数值优化。

## 3. 每个圆心上的双边估计

现在固定 $0<\delta\le1$，取任意素数 $q\in I_N$。考察矩阵 $M_U(q,z,\delta)$，行是 $B_q(z,\delta)$ 内的奇特征，列是 $U\subseteq D\cup A$ 的元素，第 $(\chi,x)$ 项为 $\chi(x)$。

[WaveTarget.stable](GoldbachWaveTarget.lean#L26) 证明，存在 $S\subseteq D\cup A$，满足

$$
|(D\cup A)\setminus S|\le c_{C,\delta}F.
$$

同一个 $S$ 对所有单位圆心 $z$ 和所有复系数 $a_x$ **同时**满足

$$
\boxed{\frac{\delta}{20}\,\varphi(q)\sum_{x\in S}|a_x|^2
\ \le\ 2\sum_{\chi\in B_q(z,\delta)}
\left|\sum_{x\in S}a_x\chi(x)\right|^2
\ \le\ 8\delta\,\varphi(q)\sum_{x\in S}|a_x|^2 .}
$$

这里 $S$ 可以随原始替换、$q$ 和 $\delta$ 改变。剔除只用于分析矩阵，没有把变更后的集合当作新的合格替换。若 $S$ 为空，双边估计仍然成立。

### 怎样选择 $S$

令 $H=\lceil4/\delta\rceil$。从 $D\cup A$ 中剔除与 $q$ 不互素的元素。另对原并集中的每个 $x$，只要能在原并集中找到 $y$ 满足下列任意一项，就剔除 $x$。

- $x\ne y$ 且 $x\equiv y\pmod q$，或 $x\equiv-y\pmod q$。
- 对某个 $1\le j\le 2H$ 有 $2^j x\equiv y$ 或 $2^j x\equiv-y\pmod q$，此时允许 $x=y$。

[碰撞计数](GoldbachWavePrune.lean) 分别覆盖 $D,D$，$D,A$，$A,D$ 和 $A,A$。每个幂次、每种符号的配对数乘以 $\varphi(q)$ 都是 $O_C(R)$。由于 $\varphi(q)\ge N/(4\ell)$，每项至多剔除 $O_C(F)$ 个元素。[总成本](GoldbachWaveClean.lean) 是 $O_C((1+H)F)$。须先固定半径，再让 $N$ 充分大。

### 为什么任意复系数都适用

记 $M=\varphi(q)\sum_{x\in S}|a_x|^2$，$w_\chi=2|\sum_{x\in S}a_x\chi(x)|^2$。由上述剔除规则及奇特征正交性，[WaveExact.vanish](GoldbachWaveExact.lean) 给出严格恒等式

$$
\sum_{\chi\ {\rm odd}}\chi(2)^j w_\chi =
\begin{cases}M,& j=0,\\0,&1\le j\le 2H.\end{cases}
$$

写 $u_\chi=\overline z\chi(2)$，$S_J(u)=\sum_{j=0}^{J-1}u^j$。利用[二重和、三重和恒等式](GoldbachWaveGram.lean) 得

$$
\sum_\chi |S_J(u_\chi)|^2 w_\chi=JM\quad (J\le 2H),\qquad
\sum_\chi \operatorname{Re}(\overline{S_{2H}(u_\chi)}S_H(u_\chi)^2)w_\chi=H^2M.
$$

三重和在弧外用 $|S_{2H}|\le2/\delta\le H/2$，弧内用 $2H$，得 $H^2M\le 2H^3\sum_{\chi\in B_q}w_\chi+H^2M/2$。由 $H\delta\le5$ 得下界。上界取 $J=\lceil1/(2\delta)\rceil$，弧内 $|S_J|\ge J/2$。见 [WaveStable.lower 与 upper](GoldbachWaveStable.lean#L54)。

## 4. 仍缺的上界

由双边估计的下界，$M_S$ 的列[线性无关](GoldbachWaveRank.lean)。对原并集的任意子集 $U$，只取 $U\cap S$ 的列，即得[秩亏上界](GoldbachWaveTarget.lean#L50)

$$
0\le |U|-\operatorname{rank}_{\mathbb C} M_U(q,z,\delta)\le c_{C,\delta}F.
$$

[WaveRemaining.fixed](GoldbachWaveRemaining.lean#L52) 证明 U4 等价于以下命题。

> 每个固定 $C\ge0$ 都有常数 $B_C>0$，使充分大的每个偶数和每组合格替换都能选出一个素数 $q\in I_N$、一个单位圆心 $z$、一个 $U\subseteq D\cup A$，满足 $|U|\ge K$ 且 $\operatorname{rank}_{\mathbb C} M_U(q,z,1/100)\le B_CF$。

充分性直接用秩亏上界。必要性取 $U=D$，用列数限制秩。任意其他预先固定的 $0<\delta\le1$ 也有[双向等价](GoldbachWaveRemaining.lean#L49)。上面引用的秩上界本身仍未证明。

这解释了为什么控制交叉和仍然不够。固定半径时，[弧内特征数](GoldbachArcSize.lean#L15) 为 $\asymp_\delta N/\ell$。第 2 节的 $4b_tK$ 仍要求 $K\ll_C F$ 才能得到量级 $R$。现有一般上界 $K\ll_C LG$ 仍多出 $L/\ell$。仅靠弧内行数限制秩也不够。

## 5. 独立核对

[检查程序](audit_wave.py) 用模 $\varphi(q)$ 的整数相位枚举特征，按相位选取闭圆弧。对 $N=4,6,\ldots,16$ 枚举 4,269 个等基数候选集合，在其中全部 312 个无配对集合上，核对 41,920 个带符号配对矩、162,432 个傅里叶系数、22,656 个均方不等式和 40,608 个平方展开。涉及复数数值的核对有浮点容差。有限恒等式不要求所有样本满足特征检验。

[较大的算例](wave-checks.json) 取 $N=2048,q=997,\delta=1$，两侧各 25 个数。所有原有素数对的小端都在 $D$ 中。新增合数均小于半数且补数为合数，$2K=50<\sqrt N\log N$ 足以验证 $C=1$ 的全部检验。总共 50 列，其中 $997$ 对应零列。剔除后余 23 列。程序用三组复系数核对全部 996 个旋转位置的双边估计。

另在 $t=0,1,166,249,498$ 五处对矩阵做精确的有限域消元。把 $996$ 次本原单位根送到模 $997$ 的 $7$，其阶恰为 $996$，故此代入给出从分圆整数环到有限域的同态。非零子式的约化可给出复数秩下界。五处的原矩阵均得秩下界 49，正好达到零列给出的上界。保留矩阵均得秩下界 23，等于列数。有限计算只核对证明中的公式。

## 6. 复核方法与范围

本版有 23 个新增 Lean 模块和 90 条新增定理声明，含辅助引理。已对照上一版的源码摘要，复用 148 个已编译的依赖模块。新增模块全部从源码编译并通过内核重放。171 个模块共 1,262 条定理声明，公理依赖只出现 `propext`、`Classical.choice`、`Quot.sound`。

使用 Python 3.10 或以上版本、Lean 4.36.0 和 mathlib 版本 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已编译 mathlib 且含对应 lake-manifest.json 的 Lean 项目目录运行以下命令。请将第一行换成解压后的 Goldbach-Wave 目录，或仓库中含本文件的 lean 目录。

~~~bash
proof_dir=/absolute/path/to/Goldbach-Wave
(cd "$proof_dir" && sha256sum -c wave-SHA256SUMS)
python3 -B "$proof_dir/audit_wave.py"
python3 -B "$proof_dir/verify_wave.py" --kernel
~~~

复核脚本在空临时目录从源码重建全部 171 个模块。已设置好 Lean 二进制路径和 LEAN_PATH 时，可加 `--use-lean-path`。

[编译记录](wave-verification.txt) · [内核重放](wave-kernel.txt) · [公理报告](wave-axioms.txt) · [校验值](wave-SHA256SUMS)

2027 年 1 月 1 日 UTC 核对的官网题面 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。官方 CLI 本地语法和导入检查通过，此项检查没有要求原题的最终证明。题目状态为 open，分题入口为 cuts_closed。未向官网预检或提交整题。
