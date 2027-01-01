# U4 第三十一版 · 乘法表数的上界与主特征所能达到的极限

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [统一上界](GoldbachFanTable.lean#L56) · [主特征下界](GoldbachFanSharp.lean#L34) · [按被删素数筛选](GoldbachFanScreen.lean#L74) · [待证条件](GoldbachFanFinal.lean#L15) · [第三十版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/ce369e19b91e75400cb9a77dafef4dec5099c0c5/research/u4-capacity/lean/TILE.md)

**U4 仍未解决。** 本版保持第三十版每张表的行数和列数，改进了表数上界的系数。以 $C=1$ 为例，按早期的替换规模估计换算，渐近系数为 23120，本版降至 1088。两数都是允许另加任意固定正误差的上界系数。它们不代表具体算例中的表数。

| 条件 | 已证结果 |
| --- | --- |
| 官网所有特征检验 | 每张表有 $m$ 格，表数 $t\le (32(C+1)(2C+15)+o(1))W$。定义见下。 |
| 仅要求所有主特征，仍保留无配对和等量替换 | 对任何严格更小的固定系数，在密度为 1 的偶数上能构造使 $t/W$ 超过该系数的完整表族。即使反复检查行列使用次数也删不掉其中任何一张表。 |
| 再用非主特征给出的同余配对 | 从被删素数集构造候选集 $S$，得到 $tm\le \lvert S\rvert+684N/L^3$。还可以在 $S$ 内重排并剔表，总损失为 $O_C(F)$。 |

## 1. 需要把表数压到哪里

对充分大的偶数 $N$，从小于 $N$ 的素数中删去 $D$，补进 $[2,N)$ 内的合数集 $A$。要求 $K=|D|=|A|$，且替换后的集合内任意两数之和都不等于 $N$，允许两数相等。固定 $C\ge0$，对 $1\le q\le\sqrt N$ 和模 $q$ 的每个狄利克雷特征 $\chi$ 都有

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le\sqrt N(\log N)^C.
$$

写 $L=\log N,\ \ell=\log L$，并记

$$
J=\frac{N}{L^2},\qquad V=\ell J,\qquad F=\frac{N\ell^2}{L^3}=\frac{\ell}{L}V,
\qquad W=\frac{N^{3/4}\ell^2}{L^3}.
$$

[官网命题](GoldbachCertificates.lean#L274) 要求 $K\ll_C F$。每张表由两个素数集合相乘，每格为 $xy$，行素数 $x$ 不超过列素数 $y$。所有格子属于 $A$，表与表之间没有相同乘积。可带标签，同一张表的标签相同。令 $w=2C+15$，每张表的尺寸为

$$
r=\left\lfloor\frac{L}{8w\ell}\right\rfloor,\qquad
s=\lceil N^{1/4}\rceil,\qquad m=rs.
$$

[第三十版的构造](GoldbachTileSupply.lean#L23) 给出 $0\le K-tm\le674N\ell/L^3$。对这样的表族，需要证明 $t\ll_C W\ell/L$。本版无条件统一上界与目标之间仍相差 $L/\ell$ 这一因子，原始大模数平方和在中间区间的估计也仍待证明。

## 2. 按较小素因子计算整批表的容量

定义 $y_a=\sqrt N/L^a$，并令 $M_a$ 为所有 $2\le x\le N$ 中可写为 $x=pq$ 且满足 $y_a<p\le q<\sqrt N L^a$ 的乘积，这里 $p,q$ 均为素数。记 $\pi(t)$ 为不超过 $t$ 的素数个数。

- [小素因子](GoldbachFanTail.lean#L40) 对每个固定非负整数 $k$，最小素因子不超过 $y_{C+1+k}$ 的补入数至多 $12J/L^k$。证明把模素数的主特征检验给出的每个素数至多 $\sqrt N L^C+1$ 个倍数，与区间内的素数个数相乘。
- [大素因子](GoldbachFanLoad.lean) 当最小素因子 $p>y_{C+1}$ 时，充分大的 $N$ 满足 $y_{C+1}^3>N$，所以合数至多有两个素因子，按重数计。固定 $p$ 后，所有表加起来最多用 $\pi(N/p)$ 格。即使 $p$ 在很多表内重复，这个额度也只计一次。
- [区间求和](GoldbachFanMertens.lean#L43) 从素数定理和分部求和出发，对固定 $1<b\le2$、充分大的 $y$ 和所有 $z\ge y$，把 $\sum_{y<p\le z}(\log p)/p$ 夹在 $b^{-1}\log(z/y)-4$ 与 $b\log(z/y)+4$ 之间。[逐行求和](GoldbachFanRows.lean#L51) 给出

$$
\frac{4a}{b^2}V-16J
\ \le\ \sum_{y_a<p\le\sqrt N}\pi(N/p)
\ \le\ 4b^3 a V+64J.
$$

取 $a=C+1$。对任意 $U\subseteq A$，设 $d_U(p)$ 为最小素因子是 $p$ 的元素数。[合并估计](GoldbachFanGlobal.lean#L36) 保留了每一行未用掉的额度

$$
 |U|+\sum_{y_{C+1}<p\le\sqrt N}\big(\pi(N/p)-d_U(p)\big)
 \le 4b^3(C+1)V+76J.
$$

因 $J=o(V)$，让 $b$ 从右边接近 1，得到 $K\le(4(C+1)+o(1))V$。取 $U$ 为所有格子的并，结合[行列取整误差](GoldbachFanVolume.lean)便得到表数上界。前面的比较基准来自早期容量估计中的 $(24C+146)V$，两种估计换到表数时主系数都乘以 $8w$。

## 3. 反复剔表的全部损失

以 $M=M_{C+2}$ 为参照，设 $\delta=\ell/L$。令 $U$ 为当前表族的格子并集。对 $f(x)=\operatorname{minFac}(x)$ 和 $g(x)=x/f(x)$ 两个函数，各按取值分组。记 $d_f(U,p)$ 为 $f(x)=p$ 的元素个数。

当格子不属于 $M$，或它的行、列中有一项在 $U$ 的使用次数不超过对应参考次数的 $\delta$ 倍，就标记它。一张表至少一半格子被标记时，可以整张删掉，再重新计算各项次数。[剔除证明](GoldbachFanPrune.lean#L54) 使用下式记录还可能产生的损失

$$
P(U)=|U\setminus M|
+\sum_{h\in\{f,g\}}\ \sum_{p\in h(M)}
       \min\{d_h(U,p),\delta d_h(M,p)\}.
$$

每一步 $P$ 的降幅至少是这一步删掉的已标记格数。即使这次删除让别的表也达到剔除条件，总删格数仍至多为初值的两倍。[计入区间界](GoldbachFanBudget.lean#L57) 得到

$$
 |T\setminus R|m\le c_C F,\qquad c_C=128(C+2)+280.
$$

$R$ 表示停止后留下的表族。每张留下的表都有严格过半的格子在 $M$ 内，且行、列两项都超过各自的阈值。[次数公式](GoldbachFanIncidence.lean) 将行使用次数写成含该行的表数乘 $s$，列使用次数写成含该列的表数乘 $r$。下文称满足这个停止条件的表族为稳定表族。

## 4. 全部主特征也不能再降低统一系数

[主特征下界](GoldbachFanSharp.lean#L34) 给出精确的量词。固定 $C\ge0$、$H<32(C+1)(2C+15)$。对每个 $\varepsilon>0$，充分大的每个 $X$ 中，至多 $\varepsilon X$ 个 $i\in[1,X]$ 无法在 $N=2i$ 实现以下构造。

1. $D,A$ 保持等量替换与无配对条件，且通过所有 $1\le q\le\sqrt N$ 的主特征检验。
2. 稳定表族覆盖 $A$ 的全部格子，使用常值标签，表数 $t\ge H W$。取介于 $H$ 和上界系数之间的系数即可得到严格不等式。

因此即使只考虑稳定表族，对任意固定 $B$，在密度为 1 的偶数上能让 $tm> B F$，见 [FanSharp.obstruction](GoldbachFanSharp.lean#L43)。这个结论没有假设或证明构造满足非主特征检验，也没有要求第三十版的多模数同余配对，不能作为 U4 的反例。

**构造和密度证明**

取略小于 $C+1$ 的正数 $a$。[候选集下界](GoldbachFanStock.lean#L60) 只统计大素因子严格大于 $\sqrt N$ 的格子，至多损失 $\pi(\sqrt N)^2$，得到 $|M_a|\ge4aV/b^2-32J$。对 $A\subseteq M_a$，因为 $y_a^2\ge\sqrt N$，同一模数 $q\le\sqrt N$ 至多有一个素因子能整除 $A$ 中的某个数。将受影响的数除以这个共同素因子，剩下互异的素数，故其个数至多 $\pi(\sqrt N L^a)\le\sqrt N L^C$。$D$ 中与 $q$ 不互素的素数至多 $q$ 个。[主特征差值](GoldbachFanRange.lean#L48) 是两种损失的差的绝对值。

令 $U_N$ 为 $M_a$ 和不超过 $N$ 的素数的并集，$B_N=\{x\in U_N:x<N,\ N-x\in U_N\}$。从 $M_a$ 移去 $B_N$ 和端点 $N$。在删去的素数中先放入 $B_N$ 里所有小于 $N$ 的素数，再补足名额。若 $|B_N|\le M_0 J$，对任意固定的 $M_0$，当 $N$ 充分大时这一步[能够实现](GoldbachFanAvoid.lean)。[排表、剔表并重新选定删去的素数](GoldbachFanPacking.lean#L53) 后，全部损失为 $O_{C,M_0}(J)$。由于 $J=o(V)$，主系数可以任意接近上界。

固定 $\eta>0$。对 $\eta X\le N\le X$ 和充分大的 $X$，所有 $U_N$ 都包含在同一个集合 $U$ 中，可取 $U=M_{a+1}(X)\cup\{p\le X:p\text{ 是素数}\}$，且 $|U|\le4X/\log X$。每个有序对只贡献给一个和，因而区间内 $|B_N|$ 的总和至多 $|U|^2$。同时 $J(N)\ge\eta J(X)$。取 $M_0=16/\eta^2$ 即得到至多 $\eta X$ 个过大的冲突集。再加上最前面的 $\eta X$ 个数并换算到偶数，得到[密度结论](GoldbachFanDensity.lean#L30)。这里没有给出有效起点。

## 5. 由被删素数计算更小的候选集

这一步使用官网**全特征**条件给出的[同时配对定理](GoldbachRootPacking.lean)。对每个 $1\le q\le\sqrt N$，除至多 $671N/L^4$ 个例外外，补入数可以单射到同标签的被删素数。标签包含模 $q$ 的余数。当 $q\lfloor N^{1/16}\rfloor\le\sqrt N$ 时，还包含 $N-x$ 在不超过 $\lfloor\exp(L/(576\ell))\rfloor$ 的全部小素数处的因子信息，含重数。详见[标签定义](GoldbachFanVote.lean#L14)与[小素数部分](GoldbachProfile.lean#L21)。

选择任意非负权重 $\lambda_q$，总和为 1。对每个模数任选一组标签 $Z_q$，只要求 $D$ 中对应这些标签的素数总数不超过 $E=N/L^4$。其中一种[可直接计算的选法](GoldbachFanScreen.lean#L32)是，设 $M=M_{C+2}$，取 $M$ 中出现且满足下式的所有标签 $j$

$$
 \#D_{q,j}\ \le\ \frac{E}{|M|}\#M_{q,j}.
$$

这里下标表示按标签分组。若 $M$ 为空则取空集。令 $h(x)$ 为 $x$ 的标签属于 $Z_q$ 的模数的总权重。先固定 $q$ 做一次单射计数，再加权求和，得到

$$
\sum_{x\in A}h(x)\le 672 N/L^4,\qquad
\#\{x\in A:Lh(x)\ge1\}\le672N/L^3.
$$

因此可以同时使用全部模数，不需要把最后的误差乘以模数个数。令

$$
S=\{x\in M:x<N,\ N-x\notin P_N\setminus D,\ Lh(x)<1\},
$$

其中 $P_N$ 为小于 $N$ 的素数集。无配对排除了与未删除素数互补的格子，区间外再损失至多 $12N/L^3$。于是[对任意表族](GoldbachFanScreen.lean#L74)均有

$$
 tm\le K\le |S|+684N/L^3.
$$

使用具体权重和标签时，可以取此界与第 2 节统一上界中较小的一个。这里没有证明总能选到让 $|S|\ll_C F$ 的权重。这个不等式把筛选损失控制到了比 $F$ 更小的量级。

**什么还需要证明**

[内部重排](GoldbachFanInterior.lean#L20)先选定配对映射。之后权重、标签集、非空模数子集 $I$ 和着色函数均可任取，只需满足上述约束、$|I|\le L\ell$、着色数不超过 $L^2\ell$。可以在 $A\cap S$ 内找到一个稳定表族 $R$，各表内着色相同。对每个 $q\in I$，每个格子都可以单射配到 $D$ 中的同余素数，对同一格子不同的 $q$ 使用不同素数。并且

$$
 K\le |R|m+(c_C+1358)F.
$$

[FanFinal.equivalent](GoldbachFanFinal.lean#L49) 因而允许把下一步缩小到以下问题。对每组合格替换，能否选出一组权重、标签集、$I$ 和着色，使满足这些条件的**所有**稳定表族都有 $|R|m\ll_C F$？这个命题和 U4 等价，目前没有证明。第 4 节的构造只刻画了主特征提供的限制，仍需利用这里的配对和标签。

## 6. 有限检查与 Lean 复核

[独立程序](audit_fan.py) 用整数验证有限情形，检查记录包含未满足充分条件的测试输入，详见[原始结果](fan-checks.json)。

- 在 $3\times3$ 方格上，枚举由 $1\times2$、$2\times1$ 和 $2\times2$ 互不相交的矩形组成的 478 个表族，配合 512 种参考集和 3 个阈值，共 734,208 组。逐次检查 1,990,656 个单表删除不等式。按固定顺序反复删除时，有 154,395 次删除依赖之前的重新计数。
- 在 9 个平方偶数上手选素因子区间 $(\sqrt N/4,4\sqrt N)$。4 个输入满足所用的充分条件并验证无配对、等量和全部主特征差值。其余 5 个未达到该构造的规模条件，未作存在性判断。例如 $N=262144$ 时 $K=5568$，512 个模数中最大的主特征差值为 230。该实验不检验非主特征。
- 另取 9 对模 60 同余的素数与乘积，按 11 个模数的普通余类做 45 组加权检查。这里使用手选的阈值，不含互补数的小素因子信息。有限实验不用于推出渐近结论。

新增 30 个 Lean 模块与 102 条定理声明，包含辅助引理。核对第三十版 207 个模块的源码摘要并复用已编译依赖。全部新增模块从源码编译并经 leanchecker 重放。全部 237 个模块的 1503 条定理声明，公理报告仅出现 propext、Quot.sound 和 Classical.choice。

复核环境为 Python 3.10 以上、Lean 4.36.0、mathlib 版本 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。在已经编译该版本 mathlib、有对应 lake-manifest.json 的 Lean 项目目录中运行，第一行使用含本说明的实际路径。

~~~bash
proof_dir=/absolute/path/to/Goldbach-Fan
(cd "$proof_dir" && sha256sum -c --quiet fan-SHA256SUMS)
python3 -B "$proof_dir/audit_fan.py" | cmp - "$proof_dir/fan-checks.json"
python3 -B "$proof_dir/verify_fan.py" --kernel
~~~

[复核脚本](verify_fan.py) 会在临时目录从头重建全部模块，已自行设置 Lean 路径的环境可以加 --use-lean-path。[编译记录](fan-verification.txt) · [内核重放](fan-kernel.txt) · [公理报告](fan-axioms.txt) · [文件摘要](fan-SHA256SUMS)

2027 年 1 月 1 日 UTC 核对的官网题面 SHA-256 为 5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a。题目显示 open，分题入口为 cuts_closed。官网命令行只做了本地语法及导入检查，未要求证明最终定理。本版是 GitHub 研究存档，未向 Goldbach.tech 预检或提交整题。
