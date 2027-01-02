# U4 第三十九版 · 多小的模数能发现失败

[第 38 版的 37 组极值](CASES.md) · [37 个最小改动次数](DISTANCES.md) · [主不等式](GoldbachBeaconBound.lean#L38) · [倍数模数](GoldbachBeaconSpread.lean#L67) · [复核记录](beacon-verification.txt) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**37 个样本的共同现象无法在整条 $420k$ 数列上持续。** 固定 $C\ge0$ 和任意容许比例 $\varepsilon>0$。可选一个固定指数 $B$，使得对每个充分大的 $X$，在 $1\le k\le X$ 内，除至多 $\varepsilon X$ 个例外，$N=420k$ 同时具有以下性质。

1. 只用主特征时，有一组合法替换能删除至少 $N\log\log N/(\log N)^2$ 个素数。
2. 每一组通过全部主特征检验的合法替换，都有一个模数 $q\le(\log N)^B$ 上的非主特征超标。可以预先检查这段范围内的全部非主特征，实际超标的 $q$ 和特征可以依赖替换。
3. 同一个超标特征提升到每个满足 $q\mid m$、$m\le\sqrt N$ 的正整数模数 $m$ 后仍然超标。即使同时小幅修改删除集和补入集，超标仍会持续。下文给出允许修改的数量。

结论也适用于任意固定正偶数 $d$ 的倍数。第一条保证两种检验的差别有实际对象可比较。第二条意味着全特征条件下根本没有合格替换，包含删除数为零的情形。**这没有排除稀疏的无限子列。** U4 要求控制每个充分大偶数上的删除数，仍未解决。

关于证明范围，本版 Lean 在不引入外部平均定理的情况下证明了[正比例结论](GoldbachBeaconMany.lean#L57)，并把上述等差数列结论证明到了[一个明确的计数前提](GoldbachBeaconDensity.lean#L66)。前提正是第 24 版 [RareSparse.all_exponents](GoldbachRareSparse.lean#L30) 取 $k=1$。以下给出两者的衔接。本次核对了旧源码和 46 个外部依赖的哈希，旧平均定理的编译沿用[当时的记录](rare-verification.txt)。

## 1. 对单个偶数的检验

令 $P$ 为小于 $N$ 的素数集，删去 $D\subseteq P$，补入 $[2,N)$ 中的合数集 $A$。合法替换要求 $|D|=|A|$ 且 $(P\setminus D)\cup A$ 中没有和为 $N$ 的一对元素，允许两次使用同一个元素。记

$$
L=\log N,\qquad \ell=\log L,\qquad J=N/L^2,\qquad V=\ell J,\qquad
T=\sqrt N\,L^C,\qquad \rho(N)=\prod_{p\mid N}\frac{p}{p-1}.
$$

令 $r(N)$ 计有序素数对 $(p,N-p)$ 的个数。一个模 $q$ 的狄利克雷特征 $\chi$ 通过检验，指

$$
|W_\chi|\le T,\qquad W_\chi=\sum_{a\in A}\chi(a)-\sum_{p\in D}\chi(p).
$$

对每个 $q\le\sqrt N$ 都要求主特征通过。暂时不给非主特征加任何假设。定义一个只需要两张整数表的量

$$
b_q=\left|\#\{p\in D:p\equiv N\bmod q\}
      -\#\{a\in A:a\equiv N\bmod q\}\right|.
$$

设 $K_C=6\cdot2097152\cdot(2(C+260)+12)$。对每个固定正整数 $a$，取 $B=32a$、$H=N/L^{B+4}$。[逐点定理](GoldbachBeaconWitness.lean#L50)给出，对充分大的偶数 $N$，只要

$$
a\,r(N)>(4K_C+1)\rho(N)J,
$$

每组满足主特征条件的合法替换都存在**同一个** $q$ 和 $\chi$ 使

$$
q\le \min(L^B,\sqrt N),\qquad q\text{ 无平方因子},\qquad (q,N)=1,
\qquad b_q>H,\qquad \chi\ne\chi_0,\qquad |W_\chi|>H>T.
$$

例如，只要 $r(N)\ge\eta\rho(N)J$，任取 $a>(4K_C+1)/\eta$ 即可。对每个固定 $B$，$L^B$ 最终小于任意固定的 $N^\delta$，其中 $\delta>0$。这里的显式常数很大，充分大的起点没有数值估计。不能把这个判据直接套在 19 万附近的偶数上。

## 2. 为什么只比较一个余数类就够

下面是[主不等式](GoldbachBeaconBound.lean#L38)。令 $x$ 为充分大的整数且 $x\le t=\lfloor N^{1/512}\rfloor$。如果每个与 $N$ 互素、无平方因子且不超过 $x^{32}$ 的 $q$ 都满足 $b_q\le H$，则

$$
r(N)\le 2\left(x^{32}H+K_C\,\rho(N)J\frac{\ell}{\log x}
                     +10\frac{N}{L^4}\right). \tag{1}
$$

**第一层只负责比较两张表。** 取 $z=x^{16}$，用原有的 Selberg 系数 $\lambda_d$ 构造

$$
w(n)=\left(\sum_{d\le z}\lambda_d\,1_{n^2\equiv nN\bmod d}\right)^2.
$$

系数绝对值至多为 1，支撑在无平方因子整数上。展开后，每项只涉及 $q=\operatorname{lcm}(d,e)\le z^2$。在可逆余数类上，条件等同于 $n\equiv N\bmod q$。若 $(q,N)>1$，可逆部分为空。不可逆部分中，删除集最多有 $q$ 个，补入集由主特征再多允许 $T$ 个。利用[余数计数](GoldbachBeaconCells.lean#L54)，逐项相加得到[转移界](GoldbachBeaconTransfer.lean#L64)

$$
\sum_{n\in D}w(n)\le\sum_{n\in A}w(n)+z^2(H+T+z^2).
$$

任一素数互补对至少删去一个端点。两端都大于 $z^2$ 时，被删端的权重为 1，所以 $r(N)\le 2(2z^2+\sum_D w)$。

**第二层只对合数计数。** 在补入集中，最小素因子不超过 $y=\sqrt N/L^{C+264}$ 的部分，利用[主特征计数和原有四次矩](GoldbachBeaconTail.lean#L68)支付至多 $2N/L^4$ 的加权误差。其余元素落在两个大素数乘积的范围内。仅用 $w$ 的平均值会留下 $1/(\log x)^2$，不足以把 $x$ 取成对数幂。

为此设 $Z=t^{16}$，在检测 $n$ 的小素因子的单余数 Selberg 权中，只保留素因子全在 $(z,Z]$ 的系数，再平方，得 $g(n)$。对两个素因子都超过 $y$ 的补入元素，$g(n)=1$。$w$ 与 $g$ 用到的素数不相交，由中国剩余定理，乘积的周期平均恰为两个平均的乘积。

删去系数后，如何保证 $g$ 的平均值仍小？在 $n$ 与所有不超过 $z$ 的素数互素时，删去的项原本就为零。这个互素条件的密度是 $\prod_{p\le z}(1-1/p)$，又与 $g$ 独立。原权处处非负，所以[删去系数后的平均值](GoldbachBeaconMask.lean#L73)最多增加 $\prod_{p\le z}p/(p-1)$ 这一因子。由[两层筛的质量估计](GoldbachBeaconMass.lean#L51)得到

$$
\operatorname{mean}(wg)\le\frac{2097152\,\rho(N)}{L\log x}.
$$

[逐行求和](GoldbachBeaconBand.lean#L40)时，边界误差由各项的短周期控制，无需按整个素数乘积估计。整个过程中要求两张表进行比较的最大模数仍为 $z^2$。把各项误差合并即得式 (1)。

取 $x=\lfloor L^a\rfloor$，则 $a\ell\le2\log x$，$x^{32}H\le N/L^4$。再用 $22aN/L^4\le\rho(N)J$，便得到第一节的逆否命题。最后，若模 $q$ 的所有特征差都至多为 $H$，由可逆余数类上的特征正交性，$b_q\le H$。主特征已通过，超标者必为非主特征。

## 3. 哪些失败会持续

把 $q$ 上的特征提升至 $m$，只会改变与 $m$ 不互素的元素贡献。这些元素在两张表中合计至多 $T+2\sqrt N\le3T$。充分大时 $H>8T$，所以每个 $q$ 的倍数 $m\le\sqrt N$ 上都能得到失败的非主特征。按模数计，至少有 $\lfloor\sqrt N/L^B\rfloor$ 项。这些特征可以来自同一导子。

对两组等量替换，令

$$
s=|D\setminus D'|+|A'\setminus A|
 =|D'\setminus D|+|A\setminus A'|.
$$

改变后每个特征差至多移动 $2s$。[稳定性定理](GoldbachBeaconSpread.lean#L67)证明，若 $4s\le H$，同一批提升特征全部仍超标。原来的两张表需要满足合法替换和主特征条件，改动后的表只需 $|D'|=|A'|$。这也给出了 $(D,A)$ 到任何通过全特征检验的等量表的距离下界。

## 4. 从单个偶数到等差数列

固定 $M>0$。由[素数表示数上界](GoldbachDensity.lean#L217)，当 $\rho(N)\le M$ 时，$r(N)\le85000MJ$。第 38 版的主特征构造在充分大时能容纳至少 $V$ 个删点，也足以打断全部原有素数互补对。[存在性证明](GoldbachBeaconNormal.lean#L24)给出了同一个 $N$ 上的可行替换。

选一个整数 $a>512(4K_C+1)M$。凡是 $\rho(N)\le M$ 且 $r(N)>J/512$ 的充分大偶数，就同时满足主特征可行与非主特征排除两条结论。由既有的素数对总计数和 $\sum_{N\le Y}\rho(N)\le6Y$，取 $M=10^9$ 可以[直接证明](GoldbachBeaconMany.lean#L57)对每个充分大的 $X$，在 $[1,2X]$ 内至少有 $X/20000000$ 个这样的偶数。此步没有用到第 24 版的外部平均定理。

记 $W(Y)$ 为 $[1,Y]$ 内满足 $r(N)\le J/8$ 的偶数个数。对相应的 $a$，未获主特征可行与非主特征排除结论的偶数个数有[上界](GoldbachBeaconDensity.lean#L21)

$$
K+W(Y)+6Y/M,
$$

其中 $K$ 为与 $Y$ 无关的起点。第 24 版的 `RareSparse.all_exponents 1` 给出充分大时 $W(Y)\le Y/\log Y$。代入 $Y=dX$，先按 $\varepsilon,d$ 选定 $M$，再令 $X$ 充分大，即得[等差数列结论](GoldbachBeaconDensity.lean#L66)。这里的 $B$ 允许依赖 $C,d,\varepsilon$。不能据此宣称一个固定的 $B$ 适合所有 $\varepsilon$。

## 5. 对无限推广的限制

假如第 38 版的同极值构造能在无穷多个目标上推广，则这些目标必须逃过所有上述排除条件。即便只要求存在一组全特征可行替换，这些目标也已落进第 24 版的稀疏例外集。这一版进一步定位了普通目标上足以排除替换的模数和余数类，并证明了失败对改动的稳定性。对例外目标的逐点上界仍未得到。

## 6. 复核方法

[验证脚本](verify_beacon.py) · [合并重放工具](replay_beacon.lean) · [公理报告](beacon-axioms.txt) · [内核记录](beacon-kernel.txt) · [校验清单](beacon-SHA256SUMS)

固定 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在下列命令中把 `$src` 改为实际的 `lean` 目录。前三条使用 Python 3.11 以上版本，整数验证和搜索脚本另需 NumPy。最后一条在有对应依赖的 Lean 项目根目录运行。单独检出研究分支时，给 `verify_beacon.py` 追加 `--openai-lean` 指向[上游固定版本](OPENAI-REVIEW.md)的 `lean` 目录。离线包已包含所选 35 份上游源码。

```powershell
$src = 'E:\U4\lean'
py -3.13 -B "$src\verify_beacon.py" --static
py -3.13 -B "$src\check_beacon.py"
py -3.13 -B "$src\audit_beacon.py"
py -3.13 -B "$src\verify_beacon.py" --kernel
```

脚本在构建目录中把 `GoldbachProductMean` 和 `GoldbachRareMean` 的首行导入改成第 38 版入口，从旧版复用 5 个模块，再加入 15 个新模块。旧文件未改动。`--kernel` 从第 38 版环境开始按依赖顺序重放这 20 个模块，检查每个模块的定理是否已加入内核且内容一致。`--separate` 另将第 35 版及以前的 322 个源码文件分别构建。重放工具与数值检查器属于验证程序，不在定理依赖图中。
