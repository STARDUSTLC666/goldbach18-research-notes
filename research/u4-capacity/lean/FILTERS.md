# U4 第十八版 · 大删除集必须覆盖哪些余数

[Goldbach.tech 题目](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [第十七版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/3760d2a6f974b32da508d63bde89334895b7f71e/research/u4-capacity/lean/PACKING.md) · [主定理](GoldbachFreeRich.lean) · [剩余命题](GoldbachFreeRemaining.lean) · [复核脚本](verify_filters.py)

**U4 仍开放。** 本版证明了一个可以直接应用的判据。若被删素数在许多素数模数下都缺少至少一个非零余数类，或至少有一类出现得很少，就能在下述条件下得到 U4 要求的数量上界。缺少哪一类，可以看完数据再决定。这个判据也适用于删除集的任意子集。

## 1. 什么时候能得到目标上界

固定 $C\ge0$，令 $N$ 为充分大的偶数。从小于 $N$ 的素数中删除 $D$，再加入同样多的合数 $A\subseteq [2,N)$。新集合中任意两个元素之和都不能为 $N$，允许两个元素相同。对于每个 $1\le q\le\sqrt N$ 及模 $q$ 的每个狄利克雷特征 $\chi$，要求

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|
\le \sqrt N(\log N)^C .
$$

称这样的替换为合格替换。记

$$
L=\log N,\quad \ell=\log L,\quad
F=\frac{N\ell^2}{L^3},\quad G=\frac{N\ell}{L^3},\quad
t=\lfloor N^{1/512}\rfloor,\quad z=t^{16},\quad X=\lfloor N^{1/16}\rfloor .
$$

U4 要求对所有合格替换证明 $|D|\ll_C F$。下面的结果适用于任意 $S\subseteq D$。给定非负整数 $k$，考察满足下列条件的素数 $p$。

1. $L^{k+1}<p\le t$，且 $p\nmid N$。
2. 对每个非零余数 $y\bmod p$ 都有

$$
\#\{n\in S\mid n\equiv y\pmod p\}>
w_N(p)=\frac{G}{p-1}+\frac{F\log p}{L p}.
$$

记这些素数的集合为 $R_k(S)$，再记 $c_C=6\cdot2097152\cdot(2(C+264)+12)$。[FreeRich.few 与 FreeRich.many](GoldbachFreeRich.lean) 证明

$$
|R_k(S)|\le L^k
\quad\Longrightarrow\quad
|S|\le \big[c_C(72+24k)+446\big]F .
$$

例如，取 $k=1$、$S=D$。只要在 $(L^2,t]$ 内至多有 $L$ 个不整除 $N$ 的素数达到第二条，就能得到 $|D|\le (96c_C+446)F$。反过来，若删除数超过这一界，则必须有超过 $L$ 个这样的素数，且**每个**非零余数的出现次数都超过上式中的下界。这里的常数很大，结论是渐近的，没有给出起始 $N$ 的数值。

## 2. 按余数分组后的统一估计

选定 $1\le m\le X^3$，对每个 $0\le r<m$ 写 $n=r+mi$。在这一组内，对每个素数 $p\le z$ 任意指定两个余数 $u_p,v_p$。只要求 $u_2\equiv v_2\pmod 2$。统计满足 $i\not\equiv u_p,v_p\pmod p$ 对所有这些 $p$ 同时成立的元素。定义

$$
E(B)=\prod_{p\in B}\frac p{p-1},
\qquad B=\{p\le t\text{ 为素数}\mid u_p\equiv v_p\pmod p\}.
$$

[FreeSieve.simultaneous](GoldbachFreeSieve.lean) 对 $S\subseteq D$ 或 $S\subseteq A$ 给出非负数 $e_r$，满足

$$
\sum_{r<m}e_r\le \frac{11N}{L^4},\qquad
\#\{\text{第 }r\text{ 组通过筛选的元素}\}
\le \frac{c_C G}{m}E(B)+e_r .
$$

一旦固定 $S,m$，这些 $e_r$ 就对所有余数选择同时有效。不同的组可以采用不同的规则。证明先对任选的一批组作一次整体估计，再逐组取最大超额，只对超额为正的组求和。虽然规则写作函数，计数及其对应的素数集都只有有限多种可能。

### 用实际覆盖的余数来计价

记 $T$ 为第 $r$ 组的任意子集，要求 $T$ 中的元素都没有不超过 $z$ 的素因子。令 $B_m(T)$ 包含所有满足下列任一条件的素数 $p\le t$。

- $p=2$。
- $p\mid m$。
- $T$ 模 $p$ 覆盖了每个非零余数。

[FreeInverse.inverse_sieve](GoldbachFreeInverse.lean) 在每一组内同时给出

$$
\varphi(m)|T|\le c_C G E(B_m(T))+m e_r .
$$

当 $p\nmid m$ 时，利用 $n=r+mi$ 将零余数和一个缺失的非零余数转到 $i$ 的坐标。若没有缺失，两个禁用余数重合。当 $p\mid m$ 时，改为对平移参数 $x\bmod m$ 取平均，每个 $i$ 恰有 $\varphi(m)$ 个 $x$ 满足 $\gcd(x+i,m)=1$。具体构造见 [FreeCoverage.chosen](GoldbachFreeCoverage.lean)。

对任意 $S\subseteq D$，取 $S'=\{n\in S\mid n>z\}$ 及 $T_r=\{n\in S'\mid n\bmod m=r\}$。[FreeThreshold.sharp](GoldbachFreeThreshold.lean) 证明，只要有一个上述范围内的 $m$ 使

$$
\sum_{r:\,T_r\ne\varnothing} E(B_m(T_r))\le J\ell\,\varphi(m),
$$

就有 $|S|\le(c_C J+441)F$。这里 $J$ 可取任意固定非负常数。删除中不超过 $z$ 的素数已计入误差。

## 3. 证明的关键步骤

**如何处理很大的辅助整数。** [FreeTarget.realise](GoldbachFreeTarget.lean) 用中国剩余定理选择平移量 $b$ 和偶整数 $M$，使 $u_p+b\equiv0$，$v_p+b\equiv M\pmod p$。这些整数可以远大于 $N$。筛权的能量只需用 $p\le t$ 中整除 $M$ 的素数计价。[FreeMoment.moment](GoldbachFreeMoment.lean) 将线性筛和的四次方按四个无平方因子除数的最小公倍数 $d$ 分组。每个 $d$ 的重数至多为 $\tau(d)^4$，同余式 $x^2\equiv Mx\pmod d$ 至多有 $\tau(d)$ 个根。由此得到与 $M,b$ 大小无关的矩估计。

**如何避免每组重复付误差。** 展开平方后，第 $d,e$ 项是模 $mde$ 的周期函数，各组选择不同规则仍保持这一周期。由于 $mde\le X^4$，[FreeTransfer.transfer](GoldbachFreeTransfer.lean) 可以调用第十七版的平方根损失估计。对新增合数，先在[半素数部分](GoldbachFreeRows.lean)按行求和，再用[矩估计](GoldbachFreeTail.lean)统一控制例外，最后[合并](GoldbachFreeMain.lean)。

**从覆盖到出现次数。** 取 $m=1$。[FreeComplete.low_cost](GoldbachFreeComplete.lean) 说明，当窗口内覆盖所有非零余数的素数至多有 $L^k$ 个时，这些素数的 $\sum (\log p)/p$ 至多为 1。小素数及 $N$ 的素因子可另行估计，总计可取 $J=72+24k$。为了得到第 1 节的次数结论，对每个未达到次数要求的素数，选出一个出现次数至多为 $w_N(p)$ 的非零余数类，并从 $S$ 中移去这些类的并集。由于

$$
\sum_{p\le N}w_N(p)\le 5F,
$$

总共移去的元素至多为 $5F$。剩下的集合若在某个素数下覆盖所有非零余数，原集合就必在该素数下满足次数要求。用上一步的计数结果再补回这 $5F$，得到常数中的 $446$。

## 4. 剩下的难点

[FreeRemaining.exact_remaining](GoldbachFreeRemaining.lean) 将本版条件加入[上一版等价归约](GoldbachRootRemaining.lean)。固定原参数 $H\ge0,k_0\ge1$，再固定 $J\ge0$ 和非负整数 $k$。保留原先的筛选、分布及配对约束。设 $V$ 是其中两次筛选配对后的剩余集。若某个 $U\subseteq V$ 满足 $2|U|\ge |V|$，且能应用第 1 节或第 2 节的充分条件，就能把 $|V|$ 控制在目标量级。

因此还需处理的是，**每一个至少占一半的子集**都拥有超过 $L^k$ 个满足次数要求的素数，而且对每个 $m\le X^3$ 都超过第 2 节的代价上限，同时原有的低代价配对覆盖也不存在。Lean 证明了上述剩余任务与 U4 的双向等价。要完成 U4，还要证明这种情况下仍有 $|V|\ll F$。

本版没有改善一般上界 $O_C(N\ell/L^2)$，与目标还差因子 $L/\ell$。覆盖充分且分布均匀的集合也可能通过这些必要条件。尚未证明 U4 或强哥德巴赫猜想。

## 5. 复核

[独立有限检查](audit_filters.py) 使用整数和有理数，覆盖 450 套余数表、13,500 次逐点比较、312 组最小公倍数和根数检查、4,950 个商余数矩形、22,100 组平移、7,239 组超额选择及 4,096 组删减样例。[检查记录](filters-checks.json) 保存了确切计数。有限样例用于检查组合计算。渐近结论由 Lean 源码证明。

2026 年 12 月 31 日通过 Goldbach 官方命令行读取题面，U4 状态为开放。[SemiprimeReduction.Published](GoldbachCertificates.lean) 中原题表达式的 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。全部 94 个文件均通过命令行本地辅助文件检查。没有将本版作为完整题解提交。

在本目录用 Python 3.11 或更新版本运行

~~~bash
sha256sum -c filters-SHA256SUMS
python3 -B audit_filters.py
~~~

完整编译使用 Lean 4.36.0 与 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已经安装依赖的 [Lake 项目](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08448dac710a863aaefa784b2b31b7838b6d70f4/lean) 根目录执行以下命令，换成实际解压路径。

~~~bash
python3 -B /path/to/Goldbach-Filters/verify_filters.py --kernel
~~~

[复核脚本](verify_filters.py) 按依赖顺序编译 94 个模块，检查 938 条定理声明的公理依赖，并对 13 个新增模块运行内核回放。新增 69 条声明，包含辅助引理。本次[编译记录](filters-verification.txt)分为原有 81 个模块和新增 13 个模块两个阶段，使用同一隔离目录。[公理清单](filters-axioms.txt)只出现 `propext`、`Classical.choice` 和 `Quot.sound`。另附[内核回放记录](filters-kernel.txt)和[文件清单](filters-SHA256SUMS)。
