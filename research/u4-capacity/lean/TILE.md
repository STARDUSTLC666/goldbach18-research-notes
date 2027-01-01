# U4 第三十版 · 大模数平方和的两端上界与中间区间下界

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [联合上界](GoldbachTileMain.lean#L29) · [固定窗口下界](GoldbachTileDensity.lean#L30) · [剩余计数条件](GoldbachTileRemaining.lean#L84) · [上一版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/41a3a3194418a7ee617d855f0a77f2aa852aed03/research/u4-capacity/lean/WAVE.md)

**U4 仍未解决。** 本版把原始差值平方和拆成许多张乘法表各自的平方和，证明总误差和分表后两端的贡献都已达到目标量级。另一个结果解释了继续缩小尾部的局限。对绝大多数目标大素数，至少固定比例的表与奇特征组合落在中间区间。要得到全量上界，仍需限制能同时出现多少张表。

## 1. 题目与记号

设 $N$ 是充分大的偶数。删去小于 $N$ 的素数中的 $D$，补入 $[2,N)$ 内的合数集 $A$，要求 $K=|D|=|A|$。替换后的集合中不能有和为 $N$ 的两数，包括两数相等的情形。写

$$
T_\chi(X)=\sum_{x\in X}\chi(x),\qquad W_\chi=T_\chi(A)-T_\chi(D).
$$

对固定的 $C\ge0$，假设每个 $1\le q\le\sqrt N$ 的每个狄利克雷特征都满足 $|W_\chi|\le\sqrt N(\log N)^C$。下文称这样的替换为合格替换。令

$$
L=\log N,\quad \ell=\log L,\quad G=N\ell/L^3,\quad F=\ell G,\quad R=NG.
$$

[官网命题](GoldbachCertificates.lean#L274) 要求 $K\ll_C F$。本版使用的旧上界为 $K\ll_C LG$。大模数取自

$$
\mathcal P_N=\{p\ \text{为素数}:N/(2\ell)<p\le N/\ell\},\qquad
E_p=2\sum_{\chi\bmod p,\ \chi(-1)=-1}|W_\chi|^2.
$$

[前期结果](GoldbachOrbitCriterion.lean) 证明，只要每组合格替换都能找到一个上述大素数使 $E_p\ll_C R$，就能推出 U4。旧判据允许左端点取等。本版选取的素数满足严格不等式。所有估计均不假设广义黎曼猜想。

## 2. 先配对，再把合数排成表

令 $w=2(C+5)+5$，定义

$$
r=\left\lfloor\frac{L}{8w\ell}\right\rfloor,\qquad
s=\lceil N^{1/4}\rceil,\qquad m=rs.
$$

以下量词顺序来自 [TileSupply.supply](GoldbachTileSupply.lean#L23) 和 [TileMain.simultaneous](GoldbachTileMain.lean#L29)。

1. 对合格替换，先为每个 $q\le\sqrt N$ 准备一批互不重用的合数与素数配对。
2. 随后任取非空的小模数集 $I\subseteq[1,\sqrt N]$，要求 $|I|\le L\ell$。也可任取一个给 $A$ 分类的函数 $g$，至多用 $L^2\ell$ 个标签。
3. 可以选出 $t$ 张表。每张表 $b$ 有素数行集 $X_b$ 和素数列集 $Y_b$，分别有 $r$ 行、$s$ 列。每格为 $xy$，且 $x\le y$。同表各格标签相同。各表的格子集 $A_b$ 两两不交，每张恰有 $m$ 个不同的合数。行集或列集本身允许重叠。
4. 对每个 $q\in I$，同一批格子上的映射 $f_q$ 单射到 $D$，满足 $f_q(a)\equiv a\pmod q$。对固定格子 $a$，不同 $q$ 用不同的素数。写 $D_{b,q}=f_q(A_b)$。两侧未覆盖数相等，满足

$$
0\le K-tm\le674G.
$$

因此对每个 $q\in I$ 和模 $q$ 的每个特征，[每张表单独成立](GoldbachTileMinor.lean#L24)

$$
T_\chi(D_{b,q})=T_\chi(A_b)=T_\chi(X_b)T_\chi(Y_b).
$$

配对后的素数表还有一条[整数约束](GoldbachTileMinor.lean#L37)。不同两行、不同两列交出的四个素数，两条对角线的乘积模 $q$ 相等，却在整数中不等。这个结论没有把模 $q$ 的同余延伸到大素数 $p$。

### 表从哪里来

[旧的配对定理](GoldbachRootPacking.lean) 给出每个小模数最多 $671N/L^4$ 个未配对数。对 $I$ 取并集，最多失去 $671G$ 个。共同覆盖的合数都有两个素因子，均不超过 $Z=\sqrt N L^{C+5}$。

把有序因子对作为二分图的边。取 $B=L^w$、$d=Z/B$。若某类尚余超过 $3Z^2/B=3N/L^5$ 条边，至少有 $d$ 列的度数达到 $2d$。逐次选择行，每次在剩余的行中至少有一行能保留当前列的 $1/B$。由 $r\le d$ 和 $N^{1/4}B^r\le d$，选完 $r$ 行还能保留至少 $s$ 列。取其中恰好 $s$ 列，移走整张表再重复。最终每类剩余至多 $3N/L^5$ 个数，总计至多 $3G$。

[图计数](GoldbachTileGraph.lean) · [共同邻居](GoldbachTileGrow.lean) · [参数估计](GoldbachTileSize.lean) · [整数乘积唯一性](GoldbachTileBlock.lean) · [逐表抽取](GoldbachTileGreedy.lean) · [共同配对损失](GoldbachTileCommon.lean)

还有一个单独的上界。[按表累计的列数](GoldbachTileColumns.lean#L38) 为 $ts\le K/r\ll_C F$。每张表任取至多 $s$ 格，包括任意每列一格的取法，所选合数及对应素数的[特征矩阵秩](GoldbachTileSample.lean#L28) 为 $O_C(F)$，其[差值平方和](GoldbachTileSample.lean#L38) 在整个目标素数区间为 $O_C(R)$。该结论只覆盖所选子集。完整的表有 $r$ 倍于列数的格子。

## 3. 对原始平方和有效的比较

先固定一种小模数配对 $q\in I$。下式中的 $\chi$ 改为大模数 $p$ 的奇特征，令

$$
v_{b,\chi}=\left|T_\chi(X_b)T_\chi(Y_b)-T_\chi(D_{b,q})\right|^2,
\qquad H_p=2\sum_b\sum_{\chi\ {\rm odd}}v_{b,\chi}.
$$

[TileCompare.bridge](GoldbachTileCompare.lean#L44) 证明，对全部 $1\le p\le N$，包括合数模数，均有

$$
\boxed{|E_p-H_p|\ll_C R.}
$$

这里 $E_p$ 仍然使用完整的 $A,D$。比较同时处理了表外残余、表内交叉项和表间交叉项。[表外部分自身的平方和](GoldbachTileCompare.lean#L33) 也有 $O_C(R)$ 上界。

证明将每个平方和展开为四个双线性和。除去对角线，奇特征的正交关系只留下正负同余碰撞和非单位元损失。因为各表在同一侧互不重叠，所有表内的同类碰撞对合计不超过全体的同类碰撞对，非单位元也至多计一次。[不重复计数](GoldbachTileAggregate.lean) 使 [TileBudget.pieces](GoldbachTileBudget.lean) 能在取绝对值后求和

$$
\sum_b \left|2\sum_{\chi\ {\rm odd}} v_{b,\chi}-2\varphi(p)m\right|\ll_C R.
$$

完整集合的主项为 $2\varphi(p)K$，两者相差的主项至多 $1348R$。估计中没有额外的表数因子。**这种比较针对所有奇特征的总和**，不能据此对原始 $W_\chi$ 逐个特征或逐个子集作同样替换。

## 4. 四次矩与两端上界

对一张表的一侧 $U$ 定义有序碰撞数

$$
J_p(U)=\#\{(x,y,u,v)\in U^4:xy\equiv uv\pmod p\}.
$$

每个元素是素数或两个素数的乘积，至多有四个正因子。给定 $xy$，方程 $uv=xy$ 在整数中最多有 [16 种有序解](GoldbachTilePairs.lean#L56)。若 $xy\ne uv$，则 $0<|xy-uv|<N^2$，它最多被三个大于 $\sqrt N$ 的不同素数整除。对任意 $Q\subseteq\mathcal P_N$ 有[总计数](GoldbachTileSpread.lean#L56)

$$
\sum_{p\in Q}J_p(U)\le16|Q|m^2+3m^4.
$$

称 $p$ 对所选配对满足碰撞条件，如果

$$
\sum_b \left(J_p(A_b)+J_p(D_{b,q})\right)\le38tm^2.
$$

对每个 $q$，不满足条件的 $p$ 至多有 $m^2$ 个。可先排除各份例外再选同一个 $p$。[素数区间计数](GoldbachTilePrimes.lean) 和[尺度比较](GoldbachTileSimultaneous.lean#L19) 给出 $|\mathcal P_N|\ge N/(4L\ell)>L^2m^2$，对充分大的 $N$ 有效。

由[四次矩展开](GoldbachTileFourth.lean) 和 $|x-y|^4\le8(|x|^4+|y|^4)$，满足碰撞条件的 $p$ 都有

$$
\boxed{\sum_b\sum_{\chi\ {\rm odd}}v_{b,\chi}^2\le304\,p\,t\,m^2.}
$$

任选实数 $d>0$，每张表另指定集合 $S_b$，允许看过特征和再选择，只要求 $d^2\sum_b|S_b|\le pt$。保留 $\chi\notin S_b$ 且 $m<dv_{b,\chi}$、$v_{b,\chi}<dm$ 的组合。令 $H_p(d,S)$ 为保留下来的两倍平方和。[两端和指定例外一起估计](GoldbachTileTrim.lean#L17) 得

$$
0\le d\big(H_p-H_p(d,S)\big)\le612\,p\,t\,m.
$$

具体地，对每个被剔除的值 $v$，用 $dmv\le m^2+v^2+\mathbf 1_{\chi\in S_b}(dm)^2$，再对所有表与奇特征求和。三项分别最多为 $1,304,1$ 倍的 $ptm^2$。

**取 $d=r$ 就得到目标量级的部分上界。** 因为 $ptm/r=pts\ll_C R$，所以

$$
H_p-H_p(r,S)\ll_C R,\qquad
\boxed{|E_p-H_p(r,S)|\ll_C R.}
$$

[直接剔除上界](GoldbachTileUpper.lean#L36) · [原始平方和与中间部分之差](GoldbachTileUpper.lean#L47) · [对整批小模数同时成立](GoldbachTileMain.lean#L29)

## 5. 固定窗口及其下界

另取 $d=1224$。记 $M_p$ 为保留组合个数，满足 $1224^2\sum_b |S_b|\le pt$，计数时只看

$$
\chi\notin S_b,\qquad m/1224<v_{b,\chi}<1224m.
$$

[TileFixed.recover](GoldbachTileFixed.lean#L62) 在碰撞条件下给出

$$
mM_p\le pK\le E_p+O_C(R),\qquad
E_p\le4896mM_p+O_C(R).
$$

这里固定窗口外的贡献先界为 $ptm/2$，再用 $ptm\le pK\le E_p+O_C(R)$ 吸收。不能把这一条读成固定窗口外的贡献已经单独达到 $O_C(R)$。

[TileRemaining.exact_single](GoldbachTileRemaining.lean#L84) 与 [exact_every](GoldbachTileRemaining.lean#L86) 给出两个等价条件。它们都以每个固定 $C$、充分大的每个偶数 $N$ 和每组合格替换为前提。

- 弱形式只要求存在一套符合覆盖与配对条件的表、一个配对模数、一个满足碰撞条件的目标大素数和一组允许剔除的列表，使 $mM_p\ll_C R$。此处配对模数无须再加大小限制，允许的大素数区间含左端点。
- 强形式允许任意指定第 2 节的 $I,g$，然后选择同一套表、配对和同一个满足碰撞条件的大素数，使这个上界对每个 $q\in I$ 和每组允许的列表都成立。

这两个命题都与 U4 双向等价。**它们的无条件证明仍然缺失。**

### 为什么只压低尾部不够

对每个小模数配对，给定表 $b$，考虑 $A_b\cup D_{b,q}$ 的 $2m$ 个输入。若没有两数模 $p$ 互为相反数（允许同一个数取两次），也没有两个不同输入模 $p$ 相等，则由正交性[精确得到](GoldbachTilePure.lean#L35)

$$
2\sum_{\chi\ {\rm odd}}v_{b,\chi}=2(p-1)m.
$$

每张表至多在 $24m^2$ 个大素数下不满足上述充分条件。对所有表合计，至多有 $96m^2$ 个大素数会影响超过四分之一的表。其余素数满足 $H_p\ge ptm$。结合四次矩条件，固定窗口内保留的能量至少是 $ptm/2$，而每项至多为 $2448m$（已计入两倍因子）。因此 [TileDensity.simultaneous](GoldbachTileDensity.lean#L30) 证明

$$
\boxed{M_p\ge pt/4896.}
$$

这个下界对每个 $q\in I$ 和每份允许的列表同时成立，大素数的共同例外至多有 $97|I|m^2$ 个。由第 4 节素数数目下界、$|I|\le L\ell$ 与 $m^2\le4L^2\sqrt N$，例外比例趋于零。[碰撞模数计数](GoldbachTileHazard.lean) · [按表合计](GoldbachTileMarks.lean#L38) · [固定窗口计数](GoldbachTileFloor.lean#L36)

这给出了下一步的具体缺口。在上述非例外素数上，要证明 $mM_p\ll_C R$，必须控制 $tm$。因为 $0\le K-tm\le674G$，表数所需的尺度与现有估计相差如下。

| 数量 | 已有上界 | 足够完成 U4 的上界 |
| --- | --- | --- |
| 替换规模 $K$ | $O_C(N\ell/L^2)$ | $O_C(N\ell^2/L^3)$ |
| 表数 $t$ | $O_C(N^{3/4}\ell^2/L^3)$ | $O_C(N^{3/4}\ell^3/L^4)$ |

两行都还差 $L/\ell$。分表和四次矩的作用是把关键贡献的位置找出来。若要借小模数配对缩减表数，仍需利用不同表、不同配对之间的算术限制。单独把每张表的大值估得更小，无法排除中间部分的正比例贡献。

## 6. 独立有限检查

[检查程序](audit_tile.py) 与 [数值记录](tile-checks.json) 包括两组实验。

- 在两侧各有 512 个顶点的图中，从 245810 条边出发，依次抽出 8201 张 $3\times2$ 的完整表，余 196604 条边，达到预设停止界 196608。
- 取 $N=8192$。三张表共用行集 $\{5,11,17,23\}$，每表使用不同的 10 个素数列。选择被删素数时纳入全部 76 个原素数对的小端，再按模 8 余类补齐。两侧各 120 个数，程序直接核对替换后没有和为 $N$ 的两数。因为 $240\le\sqrt N\log N$，取 $C=1$ 时所有特征检验都成立。这里手动取 $r=4$ 检验有限恒等式，渐近定理没有声称其行数公式在这个 $N$ 上已经适用。

程序在模 $2,4,8$ 下构造不重复的配对并检验 2430 个二阶子式。区间内共有 235 个大素数。都满足第 4 节的四次矩碰撞条件，其中 24 个还对三种配对同时满足第 5 节的无碰撞表比例要求。分别在这两个候选集合里选最大碰撞成本的素数。下表固定窗口取空剔除列表。

| 大素数 $p$ | 每种配对的组合数 | 模 2 配对的 $M_p$ | 模 4 配对的 $M_p$ | 模 8 配对的 $M_p$ | 原始 $E_p$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2113 | 3168 | 3168 | 3168 | 3168 | 492096 |
| 2467 | 3699 | 3699 | 3691 | 3695 | 586908 |

原始平方和由正负余类的整数计数求出，再用复数特征值直接计算核对。乘法表分解、四次矩、指定剔除列表和两个截断参数也分别检查。浮点比较使用显式容差。这些算例不能证明渐近上界。

## 7. Lean 复核与提交状态

新增 36 个模块和 139 条定理声明，含辅助引理。已核对上一版 171 个依赖模块的源码哈希，复用它们的已编译文件。全部新增模块均从源码编译并经 leanchecker 重放。针对全部 207 个模块的 1401 条定理声明，公理报告只出现 propext、Classical.choice 和 Quot.sound。

环境为 Python 3.10 以上、Lean 4.36.0、mathlib 版本 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。请从已编译好该版 mathlib 且有对应 lake-manifest.json 的 Lean 项目目录执行。第一行填入解压目录或仓库中含本说明的 lean 目录。

~~~bash
proof_dir=/absolute/path/to/Goldbach-Tile
(cd "$proof_dir" && sha256sum -c tile-SHA256SUMS)
python3 -B "$proof_dir/audit_tile.py"
python3 -B "$proof_dir/verify_tile.py" --kernel
~~~

[复核脚本](verify_tile.py) 会在空临时目录中从源码重建全部模块。已自行配置好 Lean 与 LEAN_PATH 的环境可加 --use-lean-path。

[编译记录](tile-verification.txt) · [内核重放](tile-kernel.txt) · [公理报告](tile-axioms.txt) · [校验清单](tile-SHA256SUMS)

2027 年 1 月 1 日 UTC 所核对的官网题面 SHA-256 为 5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a。官网显示 open，分题入口为 cuts_closed。官方 CLI 的本地语法及导入检查没有要求给出原题定理。本版为 GitHub 研究存档，未向 Goldbach.tech 预检或提交整题。
