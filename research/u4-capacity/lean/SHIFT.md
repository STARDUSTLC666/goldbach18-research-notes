# U4 第三十二版 · 用平方差和两次平移筛选乘法表

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [表数上界](GoldbachShiftBound.lean#L15) · [接入 OpenAI 证明](ShiftOpenAI.lean#L12) · [第三十一版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/d81b7f883433c2bd6d98e6e1af6fc2fc4afb7b54/research/u4-capacity/lean/FAN.md)

**U4 仍开放。** 本版证明，对每个补入数反复检验它能否参加整张表的两次平移，直到没有格子能再删。只要给模数对分配的总权重不超过 $\log\log N$，全部轮次产生的漏计仍在 U4 要求的误差量级内。剩余任务是估计筛完留下的格数。

## 1. 表数上界

固定 $C\ge0$，取充分大的偶数 $N$。从小于 $N$ 的素数集 $P$ 中删掉 $D$，补入 $[2,N)$ 内的合数集 $A$，记 $K=|D|=|A|$。替换后的集合内没有两数之和为 $N$，允许两数相等。使用[官网命题](GoldbachCertificates.lean#L274)的全部检验，对每个 $1\le q\le\sqrt N$ 和每个模 $q$ 的狄利克雷特征 $\chi$ 有

$$
 \left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le\sqrt N(\log N)^C.
$$

记 $L=\log N$、$\ell=\log L$、$G=N\ell/L^3$、$F=\ell G$。目标为 $K\ll_C F$。沿用第三十版的表，每个格子是行素数 $x$ 和列素数 $y$ 的乘积，满足 $x\le y$。每张表的尺寸为

$$
r=\left\lfloor\frac{L}{8(2C+15)\ell}\right\rfloor,\qquad s=\lceil N^{1/4}\rceil,\qquad m=rs.
$$

令 $t$ 是任一族格子互不重叠、所有乘积均在 $A$ 内的整表数。[第三十一版的候选集](GoldbachFanScreen.lean#L19)记为 $S$。给任意有限个有序模数对 $i=(p,q)$ 分配非负权重 $\mu_i$，其中 $1\le p,q\le\sqrt N$，两个模数可以相同。设 $M=\sum_i\mu_i$。从 $S$ 反复筛选得到下面定义的 $R$。本版的[主定理](GoldbachShiftBound.lean#L33)和[无额外前提的 Lean 入口](ShiftOpenAI.lean#L18)给出

$$
\boxed{\quad tm\le K\le |R|+684N/L^3+15MG.\quad}
$$

当 $M\le\ell$ 时，右侧附加项至多 $699F$。同样的筛法在 $A\cap S$ 上留下的集合 $V$ 满足 $V\subseteq R$ 且 $|A\setminus V|\le684N/L^3+15MG$。取常数标签时，给定各项筛选参数，$R$ 完全由 $D$ 和候选乘积确定，不需要知道 $A$。

| 权重选择 | 每个留下的格子满足的要求 |
| --- | --- |
| 至多 $\lfloor\ell\rfloor$ 个模数对，每对权重 1 | 每对都须通过。 |
| 任意非空的模数对集合 $I$，每对权重 $\ell/|I|$ | 失败比例严格小于 $1/\ell$，可选全部模数对。 |
| 所有权重为零 | $R=S$，恢复第三十一版的上界。 |

**何时真的压低了表数上界？** 与同一个 $S$ 的旧估计相比，需要 $|S|-|R|>15MG$。目前没有对所有允许的 $D$ 证明这种净减少。当前无条件的统一表数界仍为

$$
t\le\big(32(C+1)(2C+15)+o(1)\big)W,\qquad W=N^{3/4}\ell^2/L^3.
$$

差距是 $L/\ell$ 这一因子。若能为每个允许的 $D$ 选取总权重至多 $\ell$ 的检验，使 $|R|\ll_C F$，即可补齐 U4。先前研究中的大模数平方和中间区间估计也仍然开放。

## 2. 一格怎样通过检验

**初选。** 保留满足 $\sqrt N/L^{C+2}<x\le y<\sqrt N L^{C+2}$ 且 $xy<N$ 的素数乘积。若 $N-xy\in P\setminus D$ 则删除。再用[上一版的余类和小素因子标签](GoldbachFanVote.lean#L15)筛选。模数权重总和为 1，标记的各组标签在 $D$ 中每个模数至多占 $N/L^4$ 个素数。只保留命中标记的总权重小于 $1/L$ 的格子，得到 $S$。标记集也可以全取空集。这一层的权重与后面的 $\mu_i$ 独立。[初选漏计](GoldbachFanScreen.lean#L45)至多 $684N/L^3$。

**平移。** 固定 $i=(p,q)$。考虑不同的整数 $h_1,h_2$，分别为 $p,q$ 的倍数，要求乘积 $a$ 的两个像 $a+h_1,a+h_2$ 都属于 $D$。在 Lean 中用 $u=N+h_1,\ v=N+h_2$ 编码，两者都在 $[0,2N]$ 内，平移可以为负。每对平移只计一次，不管它支持几张表。

**平方差。** 两个不同格子若在同一行且列素数之差的绝对值为正平方，就称它们为行内邻居。列内邻居交换行列定义。平方差发生在素因子之间。举例来说，$xy$ 与 $x(y+j^2)$ 的乘积差为 $xj^2$。令 $k=\lfloor N^{c/4}\rfloor$，其中 $c>0$ 为第 4 节的绝对常数。

**反复筛选。** 设当前还剩 $B\subseteq S$。某一对平移能计入 $a\in B$ 的选择数，须存在两组格子 $U\subseteq S$ 和 $J\subseteq B\cap U$，满足以下条件。

1. $a\in J$。同一对平移将 $U$ 中每个格子送到 $D$。
2. 对 $J$ 的每个格子，在 $U$ 中至少有 $k$ 个列素数更大的行内邻居，以及 $k$ 个行素数更大的列内邻居。
3. 在 $J$ 内部，每格也各有至少 $k$ 个行内、列内邻居。这里两个方向都可以取较大或较小的素因子。每格还须属于某张完全包含在 $J$ 内的 $r\times s$ 表。

这些表可以重叠，邻居也可以在同一组的其他表内。条件 2 的较大邻居允许在初选集内，条件 3 的双向邻居必须在当前集合内。若把条件 3 也改成只许更大，任何非空有限集合都会因最大格子没有更大的邻居而最终被删空。可选用任意给定的格子标签，标签在 $A$ 上的种数至多 $L^2\ell$，要求每张支持表同色。常数标签总够用。

记[满足上述条件的平移对数](GoldbachShiftCohort.lean#L15)为 $b_i(a,B)$。格子通过模数对 $i$ 的要求是

$$
  pq\,b_i(a,B)\ge G^2.
$$

即使 $p,q$ 都接近 $\sqrt N$，也需要至少 $N\ell^2/L^6$ 对不同的平移。对每个格子，把失败的模数对的权重相加，达到 1 就删除。重复到停止。[Lean 中的定义](GoldbachShiftCore.lean#L15)直接取所有满足条件的子集之并。支持关系随集合扩大而保持，故这个并集也满足条件，而且逐轮删除不会删掉它的元素。终点恰是这个最大集合 $R$。

## 3. 为什么总损失不随轮数增长

**先找整表的两次平移。** 对任意模数 $p$、任意一批余类 $Z$，记 $A_Z,D_Z$ 为落在这些余类中的元素。[同余配对](GoldbachShiftReserve.lean#L23)给出 $|A_Z|\le |D_Z|+671N/L^4$。在 $A$ 中取任意子集，这个单侧不等式仍成立。从该子集移走一张表，再从 $D$ 中移走它模 $p$ 同余的平移像，两个计数减少相同的数目。两个模数各用一份独立的 $D$ 记录剩余素数。

对固定模数 $p$，把 $D$ 中素数数目乘以 $p$ 不超过 $2G$ 的余类合在一起。它们至多容纳 $2G$ 个目标素数，因而[其中的补入格子至多有](GoldbachShiftPlenty.lean#L37) $3G$ 个。两个模数合计至多 $6G$ 个。剩余格子超过 $15G$ 时，同时避开两类例外者超过 $9G$ 个。[两次平均](GoldbachShiftSlice.lean#L76)并排除相同平移，能找到超过

$$
 H=G(\ell/L^3)^2=N\ell^3/L^9
$$

个共用这两个平移的格子。每种颜色内，找到一张表需要超过 $3N/L^{11}$ 格，见[矩形计数](GoldbachShiftGeometry.lean#L78)。故即使分成 $L^2\ell$ 种颜色，仍有足够余量。

[整批构造](GoldbachShiftSupply.lean#L17)本身不需要平方差定理。给定任意两个模数，就能排出格子不重复的表族，每张表都有两个固定的平移，漏计至多 $15G+684N/L^3$。每一层平移像在全部表之间互不重复，两层之间允许重叠。改换模数时可以重排。加上平方差定理后还可以要求每格在相同平移下有较大的行内和列内邻居，见 [ShiftResult.Complete](GoldbachShiftResult.lean#L18)。这项排表结论与第 2 节对单格的多重选择计数分开成立。

**把一次失效算在一次删除上。** 假设按删除顺序检查，每个被删格子只在被删的时刻计数。对固定的平移对，取出当时两次都能平移到 $D$、却找不到第 2 节支持集合的格子。如果超过 $H$ 个，可先去掉较大邻居不足的格子，再反复剔除双向邻居不足或不在完整表中的格子。

- [方向固定的损失](GoldbachShiftAxis.lean#L69)和[任意删除顺序下的损失](GoldbachShiftPeel.lean#L90)各至多 $N/L^9$，详见下一节。
- 因找不到表而删除的那些格子本身不能包含一张完整同色表。否则其中最先被删的一格仍有整张表可用。故这一批至多 $3N\ell/L^9$ 个。
- 充分大的 $N$ 满足 $3\ell+2\le\ell^3$。因此能[留下非空集合](GoldbachShiftLocal.lean#L45)。回到原来的删除顺序，集合内最先被删的一格当时仍有这整个集合可以支持它，矛盾。

所以[每对平移导致的失效](GoldbachShiftCohort.lean#L45)在所有轮次合计至多 $H$ 个。在避开稀少余类的格子上，分别有超过 $2G/p,2G/q$ 种单次选择。减去相同平移后，若通过的不同平移对少于 $G^2/(pq)$，则失效的至少有 $G^2/(pq)$ 对。所有可能的平移对至多 $9N^2/(pq)$。按[两种顺序计数](GoldbachShiftLedger.lean#L49)，这部分格子至多有

$$
\frac{9N^2 H}{G^2}=9G.
$$

加回稀少余类的 $6G$，每个模数对总计至多 $15G$ 个。被删格子各自失败的总权重至少为 1，[加权求和](GoldbachShiftSavings.lean#L18)给出 $15MG$。

## 4. OpenAI 仓库提供了哪一步

本版使用 [openai/math 的固定提交](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185)，具体为[第 182 组形式化范围](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/182.md)和[平方差证明的 Main.lean](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Combinatorics/SquareDifference/Main.lean)。采用其中的自然数版本。存在绝对常数 $c>0,B_0$，对每个 $n\ge1$ 及 $E\subseteq\{0,\ldots,n-1\}$，若 $E$ 中没有两数相差正平方，则

$$
 |E|\le B_0 n^{1-c}.
$$

取 $n=\lfloor\sqrt N L^{C+2}\rfloor+1$。在一行中，按素因子从小到大，或按实际删除顺序，考虑在剩余格子中邻居少于 $k$ 个的那些格子。选其中第一格，再移去它在这批中排在后面的所有平方差邻居。每次至多移去 $k$ 格，选出的列素数两两不相差正平方。固定顺序用较大邻居，任意删除顺序用双向邻居。行列合计至多

$$
 2nkB_0 n^{1-c}\ \le\ N/L^9
$$

个例外。最后一步使用 $k=\lfloor N^{c/4}\rfloor$ 和[幂次估计](GoldbachShiftDecay.lean#L41)。这里没有给出 $c$ 或起始 $N$ 的实用数值。

同仓库[第 013 组](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/013.md)研究素数集有限修改后的加法分解，[第 007 组](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/007.md)中的固定线性形式相关性也没有直接给出这里随 $N$ 改变的补数条件。就[第 389 组算术张量曲线](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/CONTENTS.md#family-389)而言，尚未找到由其结论推出本题所需的、对所有可行替换集统一的表数或平方和估计的论证。本版没有使用这些文稿的结论。

## 5. 有限检查与证明复核

[独立程序](audit_shift.py)取行素数 $7,43,79$、列素数 $101,137,173,317$ 和 32 个[目标素数](shift-checks.json)。改用 $2\times 2$ 表，每个方向只要求一个邻居，每项检验只要求一对平移。模数对 $(11,11)$ 允许 $(6270,38610)$ 及其交换，模数对 $(4,2)$ 允许 $(25040,5370)$。各自单独筛选都剩四格。同时要求两项时，格数从 12 变 2 再变 0。两项各半权重时剩 6 格。穷举 4096 个子集和 16 种权重核对终点，另检查了长度 7 的区间上的 5040 种删除顺序。这些参数只用于检查组合逻辑，未要求官网的等量替换和特征条件。

**复核范围。** 核对上一版 237 个模块的源码摘要并复用其已编译依赖。新增 25 个研究模块，含 75 条定理声明，另有连接上游证明的 3 条声明。新增研究模块和连接文件都在警告视为错误的设置下编译。262 个研究模块通过官网 CLI 本地语法和导入检查，关闭了最终定理要求。检查了 1578 条研究声明的[公理报告](shift-axioms.txt)，以及上游两个结论和连接文件的[公理报告](shift-openai-axioms.txt)，只出现 propext、Classical.choice、Quot.sound。25 个新增研究模块、12 个移植模块和连接文件合计 38 个模块均通过 [leanchecker 重放](shift-kernel.txt)。详见[验证记录](shift-verification.txt)。

**移植说明。** 上游工具链为 Lean 4.34.1。取其 [Lean 证明源码](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Combinatorics/SquareDifference)，遵循 [Apache 2.0](openai-lean-LICENSE.txt)。81 个原文件与该提交的 Git 文件对象逐一相符。复核脚本按[摘要表的顺序](shift-openai-sources.txt)合并为 12 个模块，再应用[本项目的兼容性改动](shift-openai.patch)。改动包含对大数表达式使用带等式证明的名称、细化若干证明和修改归纳分支名。对一个引理局部关闭了递归溢出的变量命名检查。移植模块有 26 条风格、弃用和策略提示，未关闭内核检查。[构建摘要](shift-openai-build.txt)与实测编译输入相符。没有导入题目模板或引入额外数学公理。

在已编译 mathlib 提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842 的 Lean 4.36.0 项目目录运行，使用 Python 3.10 以上和 GNU patch。将 proof_dir 指向解压目录或此处的 lean 目录，将 oai 指向上述固定提交中的 lean 目录。下载的复核包已带上游原文件，可以使用下列默认路径。

~~~bash
proof_dir=/absolute/path/to/Goldbach-Shift
oai="$proof_dir/upstream/lean"
(cd "$proof_dir" && sha256sum --quiet -c shift-SHA256SUMS)
python3 -B "$proof_dir/audit_shift.py" | cmp - "$proof_dir/shift-checks.json"
python3 -B "$proof_dir/verify_shift_openai.py" --source "$oai" --sources-only
python3 -B "$proof_dir/verify_shift_openai.py" --source "$oai" --kernel
~~~

[完整复核脚本](verify_shift_openai.py)会从源码重建研究模块、平方差证明和连接文件。只运行 [verify_shift.py](verify_shift.py) 时，平方差定理保留为明示前提。已配置好 Lean 路径时可加 --use-lean-path。本次采用分步编译和内核重放，另在新目录复原全部移植源码并重编译连接文件。

2027 年 1 月 1 日 UTC 复核时，[官网 U4](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) 仍开放。题面 SHA-256 为 5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a。未向官网提交整题。本研究也没有证明强哥德巴赫猜想。
