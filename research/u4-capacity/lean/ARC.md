# U4 第二十八版 · 大素数模数下的局部平方和

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [大模数上界](GoldbachArcBand.lean#L26) · [特征个数](GoldbachArcSize.lean#L45) · [反向估计](GoldbachArcRecover.lean#L46) · [等价判据](GoldbachArcRemaining.lean#L66) · [复核脚本](verify_arc.py)

**U4 仍开放。** 本版在上一版要求的整个大素数模数区间，证明了按 $\chi(2)$ 选出的每段短圆弧上的平方和上界。圆心任意，弦长半径可以取 $M\log\log N/\log N$，其中 $M$ 任意固定。还证明了一个反向结论，若每次能在一个大素数模数上找到一段**半径固定为正数**的圆弧，满足同阶上界，就能推出 U4。两种半径之间仍有缺口。本文不假设广义黎曼猜想。

## 1. 什么已经证明了

记 $P_N$ 为小于偶数 $N$ 的素数集。取 $D\subseteq P_N$，$A$ 为 $[2,N)$ 中合数的集合，$K=|A|=|D|$。要求 $(P_N\setminus D)\cup A$ 中没有和为 $N$ 的一对，包含两个数相等的情形。定义

$$
L=\log N,\quad \ell=\log L,\quad G=N\ell/L^3,\quad F=\ell G,
\qquad W_\chi=\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d).
$$

固定 $C\ge0$，若每个正整数 $q\le\sqrt N$ 的每个狄利克雷特征都满足 $|W_\chi|\le \sqrt N L^C$，称这样的替换合格。[官网题面的逐字副本](GoldbachCertificates.lean#L274) 要求对充分大的每个偶数及每组合格替换证明 $K\ll_C F$。

[上一版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/46e8391ec6b1bcee0a36379256b14a0c3416aa78/research/u4-capacity/lean/ORBIT.md) 把原题等价地写成一个大模数平方和问题。对于素数 $q$，记

$$
I_N=[N/(2\ell),N/\ell],\quad
E_q=2\sum_{\substack{\chi\bmod q\\ \chi(-1)=-1}}|W_\chi|^2.
$$

只要在 $I_N$ 中为每组合格替换选出一个满足 $E_q\ll_C NG$ 的素数，就能推出 U4。该区间对充分大的 $N$ 确实含素数，且所有这些素数都超过 $\sqrt N$，其奇特征的导子是 $q$。

对单位复数 $z$ 和实数 $\delta>0$，把模 $q$ 的奇特征中满足 $|\chi(2)-z|\le\delta$ 的选出来，记为 $T_q(z,\delta)$。这里的距离是复平面的直线距离。记

$$
E_q(z,\delta)=2\sum_{\chi\in T_q(z,\delta)}|W_\chi|^2 .
$$

下表在充分大的偶数、任意合格替换、**每个** $q\in I_N$ 的素数和**每个**圆心 $|z|=1$ 上同时成立。

| 半径或条件 | 已证结论 | Lean 入口 |
| --- | --- | --- |
| $\delta=M\ell/L$，$M\ge0$ | $E_q(z,\delta)\le (P_C+16M\kappa_C)NG$ | [shrinking](GoldbachArcBand.lean#L26) |
| $\delta=\ell/L$ | $\dfrac{N}{160L}\le \#T_q(z,\delta)\le\dfrac{6N}{L}$ | [population](GoldbachArcSize.lean#L45) |
| $160/L\le\delta\le1$ | $\delta E_q\le20 E_q(z,\delta)+25B_C NG$ | [main](GoldbachArcRecover.lean#L46) |
| 任意 $\delta\ge0$ | $E_q(z,\delta)\le P_C NG+16\delta qK$ | [disk_bound](GoldbachArcUpper.lean#L55) |

常数与 Lean 定义对应，未作优化。令 $c_C=6\cdot2097152\,(2(C+264)+12)$，则 $\kappa_C=32c_C+30$，$B_C=8(4\kappa_C+16)$，$P_C=4(B_C+176\kappa_C)$。这里 $NG=N^2\ell/L^3$。

第一行的起点可独立于 $M$，但右边的系数随 $M$ 增长。尤其不能取 $M=\delta L/\ell$ 再把它当作常数。第二行保证即使圆心可以任选，所选特征的个数仍是 $N/L$ 量级。对每个集合的特征数估计只用到 $N,q$，不要求存在合格替换。

## 2. 离全体上界还差什么

[ArcRemaining.exact_fixed](GoldbachArcRemaining.lean#L66) 证明，U4 等价于下列断言。

> 对每个固定 $C\ge0$，存在常数 $B>0$ 与 $0<\delta\le1$，使充分大的每个偶数及每组合格替换，都能选到一个素数 $q\in I_N$ 与一个圆心 $|z|=1$，满足 $E_q(z,\delta)\le BNG$。

$q,z$ 允许随 $N,D,A$ 改变，$B,\delta$ 只依赖 $C$。也可以预先指定任何固定半径，例如 $1/100$，仍有[双向等价](GoldbachArcRemaining.lean#L69)。充分性来自表中第三行，固定半径最终满足 $\delta L\ge160$。反向只需用局部平方和不超过全体平方和。

现有结果取 $\delta=\ell/L$ 时，第三行给出的全体上界仍多出 $L/\ell$。同样，沿圆周分段再相加也会损失这个因子。上一版的[素数模数公式](GoldbachOrbitEnergy.lean#L48) 给出 $E_q=2(q-1)K+O_C(NG)$。本版没有改进 $K\ll_C LG$ 的一般上界。

还有一个可用于检验后续思路的推论。若在某列输入上 $E_q/(NG)$ 趋于无穷，则对任意固定 $0<\delta\le1$，每个圆心最终都有 $E_q(z,\delta)\ge\delta E_q/40$。因此，要证明上界，可以研究怎样在一个模数上找到一段固定半径、能量偏低的圆弧。

## 3. 证明的关键

### 3.1 正整数幂的加权平方和

对奇数 $1\le q\le N$ 和正整数 $j$，若 $m=2^j\le\lfloor\exp(L/16)\rfloor^3$，则[ArcBudget.uniform](GoldbachArcBudget.lean#L36) 证明

$$
\left|2\sum_{\substack{\chi\bmod q\\\chi(-1)=-1}}
\chi(2)^j |W_\chi|^2\right|\le B_C NG .
$$

$j=0$ 会恢复 $E_q$，不能代入这一估计。证明把平方展开成四种配对，对两列各自任取子集 $X,U$，用[奇特征正交性](GoldbachArcFourier.lean) 分别计数 $mx\equiv y$ 与 $mx\equiv-y\pmod q$。对每种符号，[配对数乘上 $\varphi(q)$](GoldbachArcCount.lean#L69) 至多为 $(4\kappa_C+16)NG$。

- 首先去掉有小素因子的元素，阈值为 $z_0=\lfloor\exp(L/512)\rfloor^{16}$。固定一个坐标后，另一个坐标至多有 $\lfloor N/q\rfloor+1$ 种选择。[例外处理](GoldbachArcFiber.lean) 使用 $m$ 与 $q$ 互素。
- 剩余的 $y$ 都是奇数，$mx$ 是偶数。因此 $y=\pm mx+b$ 中的 $b=\pm kq$ 非零，$1\le k\le 2mN/q$。令 $r=b\bmod m$，写 $y=r+mi$，则 $\pm x=i+(r-b)/m$。每个小奇素数给出两个禁用余数，分别排除 $y$ 或 $x$ 被它整除的情况。它们重合时该素数必整除 $b$，模 2 另作处理。[单行上界](GoldbachArcRow.lean#L61) 的主项至多 $2c_C G\,\rho(kq)/m$，其中 $\rho(t)=t/\varphi(t)$。
- 直接给每个 $k$ 都计入全额误差会损失一个 $m$。[共同误差界](GoldbachFreeSieve.lean) 给出每个余数 $r$ 的误差 $e_r$，其总和至多 $11N/L^4$。由于 $q$ 与 $m$ 互素，$k\mapsto\pm kq\bmod m$ 在每个长度 $m$ 的整数块上是排列。[分块求和](GoldbachArcLedger.lean#L30) 以后，乘上 $\varphi(q)$ 的误差至多 $33NG$。主项用 $\varphi(q)\sum_{k\le 2mN/q}\rho(kq)\le12mN$，恰好抵消分母 $m$。详见[合并步骤](GoldbachArcRows.lean#L45)。

### 3.2 从加权和到短圆弧

写 $u_\chi=\overline z\chi(2)$，$S_H(u)=\sum_{i=0}^{H-1}u^i$。令 $T_H$ 为在 $E_q$ 的每项上再乘 $|S_H(u_\chi)|^2$ 的和。平方展开有 $H^2$ 项，只有 $H$ 个对角项。[ArcMatrix.estimate](GoldbachArcMatrix.lean#L33) 给出

$$
|T_H-H E_q|\le H^2 B_C NG
$$

其中要求 $0\le j<H$ 所用的幂都在上一节的允许范围内。对弧内特征，若 $(H-1)\delta\le1/2$，则[三角不等式](GoldbachArcKernel.lean#L26) 给出 $|S_H(u_\chi)|\ge H/2$。所以

$$
E_q(z,\delta)\le 4B_C NG + 4E_q/H .
$$

取 $H=\lfloor L/(16+2\delta L)\rfloor+1$。[长度选择](GoldbachArcLength.lean) 验证幂次及圆弧条件。再用 $E_q\le 2qK+144\kappa_C NG$、$K\le\kappa_C LG$，得到表中第四行。取 $\delta=M\ell/L$，由 $q\ell\le N$ 得第一行。

### 3.3 用三个短和反推全体

令 $V_H$ 为在 $E_q$ 的每项上乘 $\operatorname{Re}(\overline{S_{2H}(u_\chi)}S_H(u_\chi)^2)$ 后的和。展开后每个 $0\le i,j<H$ 都恰好对应一个 $k=i+j<2H$。因此只要长度 $2H$ 所需幂次都允许，就有[下界](GoldbachArcTriple.lean#L45)

$$
H^2(E_q-2H B_C NG)\le V_H .
$$

弧外 $|S_{2H}(u)|\le2/\delta$，弧内用上界 $2H$。当 $H\delta\ge4$，[上界](GoldbachArcTriple.lean#L85) 为

$$
V_H\le2H^3 E_q(z,\delta)+\tfrac{H}{2}T_H .
$$

取 $H=\lceil4/\delta\rceil$，则 $4\le H\delta\le5$。当 $160\le\delta L$ 且 $0<\delta\le1$ 时幂次合法。代入 $T_H$ 的估计得表中第三行，恢复全体时只损失一次 $1/\delta$。

### 3.4 核对弧内特征数

单独取系数 $1_{\{1\}}$，让每个奇特征的平方权重恰为 1。这只用于正交恒等式，不要求它构成合格替换。对相关幂次 $j>0$，有 $1<2^j<q-1$，所以 [正频率的和严格为零](GoldbachArcFlat.lean#L41)。上述核函数的估计可以去掉误差项。由此[单独证明](GoldbachArcSize.lean#L15)

$$
\delta\varphi(q)/40\le\#T_q(z,\delta)\le6\delta\varphi(q)
\qquad(160\le\delta L,\quad 0<\delta\le1).
$$

取 $\delta=\ell/L$ 并用 $N/(4\ell)\le q-1\le N/\ell$ 得表中第二行。

## 4. 有限检查和复核方式

[独立脚本](audit_arc.py) 用整数相位枚举特征，再把浮点计算的加权和与整数配对数比对。对 $4,6,\ldots,16$ 上全部 4,269 个等基数候选集合，其中 312 个没有和为 $N$ 的一对，310 个通过 $C=0$ 检验。对全部 312 个集合完成 18,864 次幂次加权和检查、83,922 次带符号的余数行检查、33,536 组二重与三重求和核对。

另用 $N=128$，$D=\{5,19,23,31,61\}$，$A=\{9,33,35,51,63\}$，$q=53$。共有 26 个奇特征，$E_q=520$。取半径 $\ell/L$，圆心 $1$ 与 $-1$ 各选中 2 个特征，局部平方和分别约为 46.59 和 141.86。[记录](arc-checks.json) 只检验有限恒等式和核函数不等式，未用小样本推断渐近结论。

本版新增 21 个 Lean 模块、88 条定理，含辅助引理。复用经源码校验的上一版 127 个依赖模块，全部新增模块从源码编译并通过内核重放。148 个模块共检查 1,172 条定理声明，只出现 `propext`、`Classical.choice`、`Quot.sound`。

使用 Python 3.10 或以上、Lean 4.36.0、mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。从含对应 `lake-manifest.json` 且已编译 mathlib 的 Lean 项目运行。第一行改为含 `ARC.md` 的解压目录或仓库中的 `lean` 目录。

~~~bash
proof_dir=/absolute/path/to/Goldbach-Arc
(cd "$proof_dir" && sha256sum -c arc-SHA256SUMS)
python3 -B "$proof_dir/audit_arc.py"
python3 -B "$proof_dir/verify_arc.py" --kernel
~~~

已配置好 `lean`、`leanchecker` 和 `LEAN_PATH` 时可加 `--use-lean-path`。复核脚本从空临时目录开始编译全部源码。

[编译记录](arc-verification.txt) · [内核重放](arc-kernel.txt) · [公理报告](arc-axioms.txt) · [校验值](arc-SHA256SUMS)

2027 年 1 月 1 日 UTC 核对 Goldbach.tech 题面 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。148 份源码通过官方 CLI 本地语法和导入检查，该检查未要求原题最终证明。题目仍为 `open`，分题入口为 `cuts_closed`。没有向官网预检或提交整题。
