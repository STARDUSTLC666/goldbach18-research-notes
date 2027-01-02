# U4 研究 · 第四十一版

[逐点判据与生成关系](lean/GEM.md) · [文献与输入核对](lean/GEM-SOURCES.md) · [预选清单的条件下界](lean/GEM-LISTS.md) · [Lean 入口](lean/GoldbachGemBounds.lean#L51) · [复核记录](lean/gem-verification.txt) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**对任意固定正数 $b$，只要充分大的偶数 $N$ 有至少 $bN/\log^2N$ 个有序素数表示，就能在每张通过主检验的合法表上找到一个超标的非主特征。** 对任意固定 $\varepsilon>0$ 和充分大的 $N$，可取模数 $\le N^\varepsilon$，误差 $>N^{1-\varepsilon}$。

**采用 Yafu Wang 的少表示数定理后**，在 $[X,2X]$ 内，可能漏过检验的偶数至多有 $X^{29/225}$ 乘一个固定对数幂那么多个。任意一批候选都能从较小的子集用短整数关系生成。上游命题在本地仍是显式前提，10 个定义已逐项匹配。11 个新模块通过本地 Lean 编译和内核重放。

U4 仍开放。稀疏性和加法关系都允许孤立例外。

## 存档 · U4 第四十版

[一般极值公式和证明](lean/ANCHOR.md) · [37 组最优表的交集](lean/INTERSECTIONS.md) · [逐项数据](lean/anchor-results.csv) · [精确平衡](lean/GoldbachAnchorBalance.lean#L91) · [核验范围](lean/anchor-verification.txt) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**对于每个充分大且存在全特征可行替换的偶数，主特征极值可以精确拆分。** 固定 $C\ge0$，记 $M$ 为主特征最大删除数。只用 $N,C$ 就能列出一个合数集 $W$。每组主特征可行替换都满足 $|D|+|W\setminus A|\le M$，且 $M-|W|\le50N/(\log N)^2$。每漏掉一个必补数，距离极值至少再差一项。达到极值时，每个 $p\le32(\log N)^{C+1}$ 的素数都必须删去，补入表里恰好有一个它的倍数。

**37 个固定样本的全部必选项已精确确定。** 例如 $N=176400,C=0$，每张最优表都必须补入 7,083 个指定合数，删除 3,481 个指定素数。其余基准项都有单独的全特征最优替代方案。37 组合计核验 441,292 条替代记录。

一般 U4 仍开放。上述一般公式仍保留一个较小的优化问题，也没有排除稀疏的无穷反例子列。

## 存档 · U4 第三十九版

[小模数与无限推广](lean/BEACON.md) · [37 个构造的改动次数](lean/DISTANCES.md) · [逐项结果](lean/beacon-results.csv) · [Lean 入口](lean/GoldbachBeaconSpread.lean#L67) · [验证范围](lean/beacon-verification.txt) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**上版的同极值现象在 $420k$ 数列上只能出现在密度为零的子集内。** 固定 $C\ge0$ 和任意 $\varepsilon>0$，可选固定 $B$，使对充分大的 $X$，前 $X$ 项中除至多 $\varepsilon X$ 项外，主特征允许删除至少 $N\log\log N/(\log N)^2$ 个素数，但每组这样的合法替换都会在某个 $q\le(\log N)^B$ 的非主特征上失败。$q$ 可取无平方因子且与 $N$ 互素。失败持续到检验范围内的每个倍数模数。[本版等差数列推论](lean/GoldbachBeaconDensity.lean#L66)使用[第 24 版计数定理](lean/GoldbachRareSparse.lean#L30)取 $k=1$。另有[不依赖该定理的正比例结论](lean/GoldbachBeaconMany.lean#L57)。

对上版公布的 37 组极值构造，保留最大删除数和全部主特征条件，最少调换 3 到 27 项就能使某个非主特征超标。中位数为 10 项。[具体清单](lean/beacon-switches.json) · [整数复核](lean/check_beacon.py)

**一般 U4 仍开放。** 数列上密度为零的例外仍可能有无穷多个。本版没有给出从哪个具体偶数起必然发生分离。

## 存档 · U4 第三十八版

[37 个样本与 219 的差距](lean/CASES.md) · [一般结论与复核方法](lean/CENSUS.md) · [无限推广的后果](lean/GoldbachCensusFinal.lean#L74) · [逐项结果](lean/census-cases.csv) · [验证记录](lean/census-verification.txt) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**在 $C=0$、$N=420k$、$420\le k\le456$ 的全部 37 个样本上，全特征与仅用主特征的最大删除数相同。** 两套程序用整数算法复核了上界和达到上界的集合，覆盖 2,067,732 项特征检验。最后两项 $191100,191520$ 的普通相加上界即使取到最优，仍各高出 219。给模数 $323,391,437$ 各取一半权重，就得到可达的精确值 11,592 和 11,630。

**一般 U4 仍开放。** 对固定 $C\ge0$，若无穷多个偶数都有全特征可行替换达到主特征最大值，则 U4 为假。Lean 已验证这个条件推论。37 个有限样本没有证明该前提。具体整数表由 [重建程序](lean/audit_census.py)和[独立复算程序](lean/check_census.py)在 Lean 内核之外验证。

## 存档 · U4 第三十七版

[固定样本的精确极值](lean/MAXIMUM.md) · [一般结论与复核方法](lean/ECHO.md) · [等价定理](lean/GoldbachEchoFinal.lean#L27) · [整数证书复算](lean/check_echo.py) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**固定 $N=176400,C=0$ 时，最大删除数恰为 11,009。** 七个主特征与互补配对给出 $8055+2954$ 的上界。[删除表](lean/echo-D.txt)与[补入表](lean/echo-A.txt)达到上界，全部 53,656 项检验通过。Lean 证明了从有限证书推出最大值的定理，两套整数程序复算了具体数据。[逐模数证书](lean/echo-powers.csv) · [计算摘要](lean/echo-checks.json)

**一般 U4 仍开放。** 令 $L=\log N$，$\ell=\log L$，$F=N\ell^2/L^3$。设 $K$ 为删除数，$H$ 为原素数个数，$r(y)$ 计第一个数来自补入集、第二个数来自替换后集合的有序表示。对充分大的偶数，若 $K>4096F$，则至少有 $N/(128L^2)$ 个不同的正偶数 $y=N\pm kp$ 满足 $r(y)\ge K/(48L)$。其中 $p$ 为大素数，$1\le k\le16L^3/\ell$。

- [预选模数](lean/GoldbachEchoModel.lean#L24)对所有合格替换通用，处理到 $\sqrt N$，允许素数幂和一般合数。[大素数上的配对误差](lean/GoldbachEchoCritical.lean#L58)进一步给出非零偏移上的计数限制。
- 在第三十六版剩下的低偏差情形，只须证明[选定整数和的表示总数](lean/ECHO.md)为 $O_C(FH/L)$。还未证明这条上界。
- 新增 19 份 Lean 源码、98 条定理声明，含辅助引理。[验证范围](lean/echo-verification.txt) · [内核重放](lean/echo-kernel.txt) · [公理审计](lean/echo-axioms.txt) · [复核脚本](lean/verify_echo.py)

## 存档 · U4 第三十六版

[中文证明与复核方法](lean/PRISM.md) · [OpenAI 数学仓库选读](lean/OPENAI-REVIEW.md) · [共同名单定理](lean/GoldbachPrismCover.lean#L106) · [联合平方和](lean/GoldbachPrismMoment.lean#L61) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 记 $L=\log N$，$\ell=\log L$，$K$ 为删除数。本版证明，若通过全部特征检验且 $K\ge N\ell^2/L^3$，则存在一份至多 $O_C(L^4/\ell^2)$ 个例外素数的名单。对不含这些素因子、介于 $2$ 和 $\lfloor N^{1/16}\rfloor^3$ 之间的每个无平方因子模数，删除集和补入集在任意一组可逆余数类上的占比与均匀占比之差都小于 $2/L$。名单依赖于具体替换，模数之间可以共享素因子。

- 利用 [openai/math 第 013 组](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/013.md)的两条有限结论，按合数的最小素因子应用加法大筛，再把[中心化分解](lean/GoldbachPrismLift.lean)换成乘法特征平方和。未使用 GRH。
- [充分条件与剩余命题](lean/GoldbachPrismMoment.lean#L72)给出平方和足够大时的目标上界。对平方和较小的候选，仍需证明 $K\ll_C N\ell^2/L^3$。[枚举算例](lean/prism-checks.json)展示了各个素数上的分布完全均匀，合数模数上的相对偏差却达到 $1/2$ 的情况。
- 新增 13 份 Lean 源码、80 条定理声明，含辅助引理。新增模块和 35 份上游源码构成的合并模块均通过内核重放。[验证记录](lean/prism-verification.txt) · [公理审计](lean/prism-axioms.txt) · [复核脚本](lean/verify_prism.py) · [整数复算](lean/audit_prism.py)

## 存档 · U4 第三十五版

[中文说明与复核方法](lean/RELAY.md) · [共同清单定理](lean/GoldbachRelayRate.lean#L71) · [等价命题](lean/GoldbachRelayFinal.lean#L84) · [整数算例](lean/relay-checks.json) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 设 $L=\log N$、$\ell=\log L$。固定 $C\ge0$ 后，对充分大的 $N$，可以在给出任何替换之前选定一份至多 $N\ell^3/L^4$ 个特征的清单，其中包含所有主特征。若一组合法替换通过清单上的 $\sqrt N L^C$ 检验，就存在一组删除数至少相同的合法替换，通过全部特征的 $\sqrt N L^{C+1}$ 检验。新旧替换可以不同。进一步保留任意固定的额外误差 $\varepsilon\sqrt N$ 时，清单长度只需乘上依赖 $C,\varepsilon$ 的常数。

- [带整数下界的取整](lean/GoldbachRelayRound.lean#L82)不损失最低删除数。[稀疏集合上的取样误差](lean/GoldbachRelayTail.lean#L31)把共同清单长度降到了 $o(N\ell^2/L^3)$。仍待证明的是删除数本身满足 $O_C(N\ell^2/L^3)$。
- $N=176400$、$C=0$ 时，[15 个删除集](lean/RELAY.md)的所有补入方案至少需要 15 个非主特征才能同时排除。15 个本原特征配合三个主特征足够。其中一组替换通过 53,656 项检验中的 53,655 项，只有模 420 的一个特征超标。
- 新增 9 份 Lean 源码、51 条定理声明，包含辅助引理。新增模块全部通过内核重放。[验证记录](lean/relay-verification.txt) · [公理报告](lean/relay-axioms.txt) · [复核脚本](lean/verify_relay.py) · [独立算例复核](lean/check_relay_tables.py)

## 存档 · U4 第三十四版

[中文说明与复核方法](lean/POLAR.md) · [等价定理](lean/GoldbachPolarFinal.lean#L32) · [分离证据](lean/GoldbachPolarDual.lean#L59) · [算例复算](lean/audit_polar.py) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 本版把寻找补入集的问题转成对被删素数集 $D$ 寻找排除证据。给每个数算一个特征组合的得分，再把候选合数按互补对分组。每对最多取一端的正分。若 $D$ 的总分严格超过所有互补对的得分上界与检验误差之和，同一个 $D$ 的所有补入方案均被排除。

- [有限分离定理](lean/GoldbachPolarDual.lean#L59)给出分数解与排除证据之间的精确二择一结论。[同时取整](lean/GoldbachPolarFine.lean#L74)保持总数与互补限制，对全部特征增加的误差为 $o(\sqrt N)$。
- 任意固定自然数 $k$ 后，U4 等价于为所有过大的 $D$ 找到长度 $\lceil N/(\log N)^{2k}\rceil$ 的[等权清单](lean/GoldbachPolarFinal.lean#L17)和有界整数常数。这里利用了原题对全部固定检验指数的量化。尚未证明这些清单总能找到。
- [新上界](lean/GoldbachPolarScreen.lean#L72)可用于如下算例。取 $N=176400$、$C=0$。删去 8001 个模 4 余 1 的素数，存在同样大小且通过所有 420 个主特征检验的补入集。用 7 个主特征和 1 个非主特征，可将这整个删除集排除，严格余量为 335。[整数计算结果](lean/polar-checks.json)
- 新增 29 个模块、103 条定理声明。全部新增模块通过 Lean 内核重放。[复核脚本](lean/verify_polar.py) · [验证记录](lean/polar-verification.txt) · [公理报告](lean/polar-axioms.txt)

## 存档 · U4 第三十三版

[中文说明与复核方法](lean/QUOTA.md) · [两条上界合用](lean/GoldbachQuotaFinal.lean#L15) · [表数差值极限](lean/GoldbachQuotaFinal.lean#L56) · [接入平方差证明](lean/QuotaOpenAI.lean) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 本版精确计算了两条逐行上界之差，并降低了上一版反复筛选产生的误差。记 $L=\log N$、$\ell=\log L$、$W=N^{3/4}\ell^2/L^3$。

- 调整逐行计数的素数分界点，并排除列素数小于行素数的位置。相对于[原分界点下的有限和](lean/GoldbachQuotaWindow.lean#L15)，候选格数上界减少 $(4\log 2+o(1))N/L^2$，换算成整表上界减少 $(32(2C+15)\log 2+o(1))W/\ell$。两个极限都只描述上界公式的差值。
- 按被删素数的余类计数给候选格分配权重，再同时利用每行的数量限制和互补两数不能同时入选的约束。[直接上界](lean/GoldbachQuotaDirect.lean#L40)不需要枚举整张平移表。[结合 OpenAI 平方差定理的版本](lean/GoldbachQuotaResult.lean#L15)将同一筛选过程的误差项从 $15MN\ell/L^3$ 降到 $(1+14/\ell^2)MN\ell/L^3$，其中 $M$ 为模数对的权重总和。
- [剩余任务](lean/GoldbachQuotaDirect.lean#L55)是对所有允许的替换控制剩余权重。统一表数界仍差 $L/\ell$ 这一因子，大模数平方和中间区间上界也还未证明。
- 新增 22 个主链模块、78 条定理声明和一个外部证明连接文件。新增文件全部通过 Lean 内核重放。[复核脚本](lean/verify_quota_openai.py) · [检查记录](lean/quota-verification.txt) · [公理报告](lean/quota-axioms.txt) · [有限复算](lean/quota-checks.json)

## 存档 · U4 第三十二版

[中文说明与复核方法](lean/SHIFT.md) · [反复筛选的表数界](lean/GoldbachShiftBound.lean#L15) · [Lean 证明入口](lean/ShiftOpenAI.lean#L18) · [OpenAI 平方差定理](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/182.md) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 本版证明，在原题全部特征检验下，给定任意两个模数，可以把几乎全部补入数排成整表。每张表都有两种固定平移将全表送入被删素数中。利用平方差定理，还可以在候选集里反复删除缺少完整表、同行或同列平方差邻居、以及可用平移对太少的格子。

记 $L=\log N$、$\ell=\log L$。从上一版的候选集 $S$ 开始筛选，令 $R$ 为不再发生删除时的集合，$M$ 为各有序模数对的权重总和。对原有尺寸的 $t$ 张不重叠整表，每表 $m$ 格，有

$$
 tm \le K \le |R|+684N/L^3+15M N\ell/L^3.
$$

- 总权重 $M\le\ell$ 时，所有轮次的总误差仍在 U4 的目标量级内。要改善上一版的数值上界，需证明删掉的候选格数超过新增误差。
- [剩余任务](lean/SHIFT.md#1-表数上界)是统一证明 $|R|\ll_C N\ell^2/L^3$ 或给出等强估计。当前统一表数上界仍差 $L/\ell$ 这一因子。
- 新增 25 个研究模块、75 条定理声明，外加接入上游证明的 3 条声明。移植所用的 81 个原文件来自固定版本。新增研究模块、移植模块和连接文件均通过内核重放。[复核脚本](lean/verify_shift_openai.py) · [检查记录](lean/shift-verification.txt) · [公理报告](lean/shift-openai-axioms.txt) · [独立有限检查](lean/audit_shift.py)

## 存档 · U4 第三十一版

[中文说明与复核方法](lean/FAN.md) · [表数上界](lean/GoldbachFanTable.lean#L56) · [主特征下界](lean/GoldbachFanSharp.lean#L34) · [全特征筛选](lean/GoldbachFanScreen.lean#L74) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 本版保留第三十版的表格尺寸。记 $L=\log N$、$\ell=\log L$ 和 $W=N^{3/4}\ell^2/L^3$。对每个固定 $C\ge0$ 及任意 $\varepsilon>0$，充分大时表数满足

$$
 t\le\big(32(C+1)(2C+15)+\varepsilon\big)W.
$$

- 只要求全部主特征检验时，上述系数不能再降低。对密度为 1 的偶数，存在逼近该系数的表族，仍满足等量替换、无配对和行列高频条件。构造未验证非主特征。
- 使用官网全部检验时，可以依据被删素数和多个模数筛选候选乘积。筛选最多漏掉 $684N/L^3$ 个补入数。[重排和反复剔表](lean/GoldbachFanInterior.lean#L20)后，损失仍在 U4 的目标量级内。
- [剩余问题](lean/GoldbachFanFinal.lean#L15)是把筛选后留下的表数控制到 $O_C(W\ell/L)$。当前统一估计仍差 $L/\ell$ 这一因子。没有向官网提交整题。

新增 30 个 Lean 模块与 102 条定理声明，含辅助引理。[检查记录](lean/fan-verification.txt) · [内核重放](lean/fan-kernel.txt) · [公理报告](lean/fan-axioms.txt) · [独立程序](lean/audit_fan.py)

## 存档 · U4 第三十版


[中文说明与复核方法](lean/TILE.md) · [大模数平方和估计](lean/GoldbachTileMain.lean#L29) · [固定窗口下界](lean/GoldbachTileDensity.lean#L30) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 记 $L=\log N$、$\ell=\log L$、$R=N^2\ell/L^3$。本版证明，对 $N/(2\ell)<p\le N/\ell$ 内选出的共同大素数，可以把原始差值平方和与逐表平方和之差控制到 $O_C(R)$。

- 把新增合数排成 $t$ 张由两组素数相乘得到的表，每张 $r\asymp_C L/\ell$ 行、$\lceil N^{1/4}\rceil$ 列，共 $m$ 格。表外至多 $674N\ell/L^3$ 个数。可同时配对到多组小模数下的被删素数。
- 令 $v$ 为每张表和对应被删素数集在单个奇特征下的差值模方。分表后，[两端](lean/GoldbachTileUpper.lean#L36) $v\le m/r$ 或 $v\ge rm$ 的贡献合计为 $O_C(R)$。完整平方和在中间区间的上界仍待证明。
- [固定窗口计数](lean/GoldbachTileRemaining.lean#L84) 给出等价判据。另证绝大多数大素数上，至少 $pt/4896$ 个表与奇特征的组合落入 $m/1224<v<1224m$。现有表数估计仍差一个 $L/\ell$ 因子。
- 新增 36 个 Lean 模块和 139 条定理声明，含辅助引理。[复核脚本](lean/verify_tile.py) · [有限检查](lean/audit_tile.py) · [内核重放](lean/tile-kernel.txt)

## 存档 · U4 第二十九版

[中文说明与复核方法](lean/WAVE.md) · [交叉和均方上界](lean/GoldbachWavePair.lean#L47) · [任意复系数的双边估计](lean/GoldbachWaveTarget.lean#L26) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 记 $K=|D|=|A|$、$L=\log N$、$\ell=\log L$、$F=N\ell^2/L^3$。本版研究固定半径的圆弧，保留圆弧边界。

- 对每个奇数 $\sqrt N<q\le N$，等距旋转圆心 $\varphi(q)$ 次。弧内新增合数与被删素数的复交叉和，以及两倍差额平方和偏离 $4K$ 乘以弧内奇特征个数的误差，均方根均为 $O_C(N^2\ell/L^3)$。[三项同时估计](lean/GoldbachWaveTail.lean#L20)
- 固定 $0<\delta\le1$。对 $[N/(2\ell),N/\ell]$ 内每个素数 $q$，在 $D\cup A$ 中剔除 $O_{C,\delta}(F)$ 列后，弧内特征矩阵对每个圆心都有线性无关的列。[秩亏已控制](lean/GoldbachWaveTarget.lean#L50)，足以推出 U4 的[秩上界](lean/GoldbachWaveRemaining.lean#L49) 仍待证明。
- 新增 23 个 Lean 模块、90 条定理声明，含辅助引理。[复核脚本](lean/verify_wave.py) · [有限检查](lean/audit_wave.py) · [内核重放](lean/wave-kernel.txt)

## 存档 · U4 第二十八版

[中文说明与复核方法](lean/ARC.md) · [大素数模数上的局部平方和](lean/GoldbachArcBand.lean#L26) · [特征个数](lean/GoldbachArcSize.lean#L45) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 记 $L=\log N$、$\ell=\log L$，$W_\chi$ 为新增集与删除集的特征和之差。本版把局部平方和上界推进到上一版要求的大素数模数区间 $[N/(2\ell),N/\ell]$。

- 对区间内每个素数和单位圆上每个圆心 $z$，选取 $|\chi(2)-z|\le\ell/L$ 的奇特征。其数量介于 $N/(160L)$ 和 $6N/L$，这些特征的 $|W_\chi|^2$ 之和为 $O_C(N^2\ell/L^3)$。
- [反向估计](lean/GoldbachArcRecover.lean#L46) 证明，只要对每组合格替换在一个模数、一个圆心上把同阶上界推广到某个固定正半径，即可推出 U4。已证明[双向等价](lean/GoldbachArcRemaining.lean#L66)，固定半径的上界仍待证明。
- 新增 21 个 Lean 模块、88 条定理，含辅助引理。[复核脚本](lean/verify_arc.py) · [有限检查](lean/audit_arc.py) · [内核重放](lean/arc-kernel.txt)

## 存档 · U4 第二十七版

[中文说明与复核方法](lean/ORBIT.md) · [平方和上界](lean/GoldbachOrbitEnergy.lean) · [等价判据](lean/GoldbachOrbitCriterion.lean) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 记 $L=\log N$、$\ell=\log L$，$W_\chi$ 为新增集与删除集的特征和之差。本版直接估计非负量 $E_q=2\sum_{\chi\bmod q,\ \chi(-1)=-1}|W_\chi|^2$。

- 对充分大的每个偶数和每组合格替换，所有满足 $\varphi(q)L\le N$ 的模数都满足 $E_q\ll_C N^2\ell/L^3$。
- 对每个素数 $q$，$E_q$ 与 $2(q-1)|D|$ 的差的绝对值至多为 $O_C(N^2\ell/L^3)$。因此，只需在 $[N/(2\ell),N/\ell]$ 内为每组合格替换找到一个满足上行平方和上界的素数。该要求与原题等价，尚未证明。
- 另给出[上一版混合和在特征子族上的上界](lean/GoldbachOrbitTarget.lean)。新增 22 个 Lean 模块、94 条定理，含辅助引理。[复核脚本](lean/verify_orbit.py) · [有限检查](lean/audit_orbit.py) · [内核重放](lean/orbit-kernel.txt)

## 存档 · U4 第二十六版

[中文说明与复核方法](lean/SIGNAL.md) · [误判上界](lean/GoldbachSignalReadout.lean#L40) · [等价判据](lean/GoldbachSignalRemaining.lean) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 本版直接使用题目对删除集和新增集的特征和检验，不用广义黎曼猜想。

- 只用模 $N$、导子超过 $\sqrt N$ 的奇特征，或者只用偶特征，即可辨认可放回的被删素数。对每个固定自然数 $j$，充分大的 $N$ 上误判总数至多 $5N/(\log N)^j$。
- 用全体素数的特征和与替换差额构成两个实数，分别对应奇特征和偶特征。官网原题等价于证明其中较小者有 $O_C(N(\log\log N)^2/(\log N)^3)$ 的单侧上界。这个上界尚未证明。
- [复核脚本](lean/verify_signal.py) · [有限检查](lean/audit_signal.py) · [编译记录](lean/signal-verification.txt) · [内核重放](lean/signal-kernel.txt) · [公理报告](lean/signal-axioms.txt) · [校验和](lean/signal-SHA256SUMS)

## 存档 · U4 第二十五版

[中文说明与复核方法](lean/TRACE.md) · [逐项取绝对值的损失](lean/GoldbachTraceTriangle.lean#L54) · [大导子配对](lean/GoldbachTraceRobust.lean) · [剩余命题](lean/GoldbachTraceRemaining.lean) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 本版核对了《算术张量曲线》与狄利克雷特征和的联系，证明了直接使用单个特征估计的局限。设 $R(N)$ 为有序素数表示数，$F=N(\log\log N)^2/(\log N)^3$。

- 无条件地，所有非主特征的 $|\psi(N,\chi)|^2$ 之和最终超过 $N^2$ 的任意固定倍数。反射恒等式需要奇特征和偶特征之间的抵消。
- 在文中给出的单个特征和估计成立时，即使可以任选奇扭转、删去少量配对，本版给出的全体偶数配对判据仍等价于沿偶数 $R(N)/F\to\infty$。这足以推出 U4，判据本身尚未得到证明。
- [无条件归约](lean/GoldbachTraceRemaining.lean#L68) 保留可能违反特征和估计的情形。仍需限制可以放回的被删素数的个数。

[重编译脚本](lean/verify_trace.py) · [有限核对](lean/audit_trace.py) · [编译结果](lean/trace-verification.txt) · [公理报告](lean/trace-axioms.txt) · [内核重放](lean/trace-kernel.txt) · [校验和](lean/trace-SHA256SUMS)

## 存档 · U4 第二十四版

[中文证明与复核方法](lean/RARE.md) · [连续偶数上的归约](lean/GoldbachRareRun.lean) · [逐点估计](lean/GoldbachRareShift.lean) · [例外目标计数](lean/GoldbachRareCount.lean) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 令 $L=\log N$、$\ell=\log L$、$F=N\ell^2/L^3$。本版分别处理单个大偶数上的删除上界和允许合格替换的偶数有多少。

- 对任一列 $U=D$ 或 $A$，从 $N$ 到 $N+\lfloor\ell\rfloor$ 检查所有偶数 $y$。至多 $O_C(F)$ 个元素 $x\in U$ 能在某个位置使 $y-x$ 为素数、属于 $A$ 或不含任何不超过 $\lfloor\exp(L/512)\rfloor^{16}$ 的素因子。若能在任意一列把其余元素也控制到 $O_C(F)$，则可完成原题。见 [RareRun.exact_run](lean/GoldbachRareRun.lean)。
- 对每个固定的 $C\ge0$ 和自然数 $k$，在 $[1,X]$ 中允许合格替换的偶数只有 $o(X/(\log X)^k)$ 个。任意一组替换之后，$[N/2,N]$ 中保留的有序素数对不足或等于 $N/(32L^2)$ 组的偶数，都落在同一份稀疏名单内。名单只依赖普通素数表示数。见 [RareShared.shared](lean/GoldbachRareShared.lean) 和 [RareNearby.union_bound](lean/GoldbachRareNearby.lean)。

本版新增 24 个 Lean 模块、95 条定理声明，含辅助引理。逐点版可独立于社区解析数论模块复核，稀疏性计数另需 46 个固定版本的社区模块。完整证明仍缺少对剩余元素的统一上界。未向 Goldbach.tech 提交整题。

[验证脚本](lean/verify_rare.py) · [独立算例](lean/audit_rare.py) · [验证记录](lean/rare-verification.txt) · [公理依赖](lean/rare-axioms.txt) · [校验清单](lean/rare-SHA256SUMS)

## 存档 · U4 第二十三版

[中文证明与复核方法](lean/BALANCE.md) · [原集合上界](lean/GoldbachBalanceOriginal.lean) · [跨轮分布](lean/GoldbachBalanceCoverage.lean) · [等价归约](lean/GoldbachBalanceRemaining.lean) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 记 $L=\log N$、$\ell=\log L$、$F=N\ell^2/L^3$、$Z=\lfloor\exp(L/(1024\ell))\rfloor$。下述结论对充分大的 $N$ 和合格替换成立。

- 将任一列的任意子集按一个允许的模数 $m$ 分组。对每组 $T$，用 $d_p(T)$ 表示模 $p$ 的实际分布与非零类均匀分布的总变差。[累计偏差](lean/GoldbachBalanceOriginal.lean) $\sum_{p\le Z,\,p\nmid m}(d_p(T)-1/L)_+^2$ 至少为 $32\log(L/\ell)$ 的所有组，合计只有 $O_C(F)$ 个元素。该结论对每个 $m$ 分别成立，计数包括原集合的全部元素。
- 若初始删除子集超过[指定常数](lean/GoldbachBalanceAlternative.lean)乘以 $F$，则在 $p\le Z$ 的素数中，少于 $1/L$ 的素数需要排除。对其余素数，任意一组非零余数的实际占比和均匀占比之差的绝对值均小于 $3/L$。[同一份例外素数名单](lean/GoldbachBalanceCoverage.lean)用于左右两列和所有轮次，分母取各列当轮人数。

满足这些分布条件的稳定集合仍需要规模上界。一般界与目标相差 $L/\ell$。本版新增 31 个 Lean 模块和 121 条定理声明，含辅助引理。[227 个模块从源码编译通过](lean/balance-verification.txt)，[1,386 条定理声明的公理依赖](lean/balance-axioms.txt)和[新增模块的内核回放](lean/balance-kernel.txt)均已检查。

~~~bash
cd lean
sha256sum -c balance-SHA256SUMS
python3 -B audit_balance.py
~~~

## 存档 · U4 第二十二版

[中文证明与复核方法](lean/DEFICITS.md) · [素数占比](lean/GoldbachDeficitCoverage.lean) · [分组上界](lean/GoldbachDeficitTail.lean) · [带权判据](lean/GoldbachDeficitCertificate.lean) · [剩余命题](lean/GoldbachDeficitRemaining.lean) · [Goldbach.tech 题目](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 本版证明了两项结果。记 $L=\log N$、$\ell=\log L$、$F=N\ell^2/L^3$，只考虑充分大的 $N$ 和合格替换。

1. 把任一列的元素按允许的模数 $m$ 分组。对一个组，在每个 $p\le\exp(L/(1024\ell))$、$p\nmid m$ 的素数上，统计人数至多等于均分人数四分之一的非零余数类占比。若这些比例之和至少为 $4\log(L/\ell)$，就把该组计入。[所有计入的组](lean/GoldbachDeficitUniform.lean)合起来只有 $O_C(F)$ 个元素。这个结论对每个 $m$ 分别成立。
2. 若初始删除子集超过[指定常数](lean/GoldbachDeficitAlternative.lean)乘以 $F$，则在上述素数范围内，超过 $255/256$ 的素数各自只需少于 $4L$ 个例外余数。其余每个非零余数在左右两列的人数都严格超过对应稳定列长度除以 $4(p-1)$。例外余数可以固定，所有轮次共用。[素数个数估计](lean/GoldbachDeficitFrequency.lean)也适用于由 2 起算、终点充分大的每个较短范围。

还需给出分布接近均匀的稳定集合的上界。一般界与目标相差 $L/\ell$。新增 23 个 Lean 模块、73 条定理声明（含辅助引理）。[196 个模块从源码编译通过](lean/deficits-verification.txt)，[1,265 条声明的公理依赖](lean/deficits-axioms.txt)和[新增模块的内核回放](lean/deficits-kernel.txt)均已检查。可在本目录快速复核。

~~~bash
cd lean
sha256sum -c deficits-SHA256SUMS
python3 -B audit_deficits.py
~~~

## 存档 · U4 第二十一版

[中文证明与复核方法](lean/PRODUCTS.md) · [计数判据](lean/GoldbachProductThreshold.lean) · [素数个数下界](lean/GoldbachProductGrowth.lean) · [跨轮共用的例外](lean/GoldbachProductCommon.lean) · [剩余命题](lean/GoldbachProductRemaining.lean) · [Goldbach.tech 题目](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 本版证明了大删除集必须满足的一条必要条件。沿用第二十版的两列筛选，左列起始于被删素数的任意子集 $S$，右列起始于新增集合中指定区间内的半素数。固定题设参数 $C$ 和筛选参数 $b$，记 $L=\log N$、$\ell=\log L$。对充分大的 $N$，若 $|S|>K_{C,b}N\ell^2/L^3$，则满足下述要求的素数 $p\le \exp(L/(64\ell))$ 的个数严格大于

$$
\exp\left(\frac{1}{2048}\sqrt{\frac{L}{\ell}}-1\right)-1.
$$

每个这样的 $p$ 至多允许一个例外非零余数。在其余所有非零余数类中，两列的元素个数都超过[给定门槛](lean/PRODUCTS.md)。两列在所有轮次共用同一个例外。证明中对每个余数分别选择人数较少的一列，再用[乘积筛](lean/GoldbachProductGlobal.lean)合并估计。

若稳定后两列都足够大，上述限制还适用于初始左列中[每个至少占一半的子集](lean/GoldbachProductAlternative.lean)，每次从该子集重新筛选。尚缺满足这些限制的稳定集合的上界。一般界与目标仍差 $L/\ell$。

新增 30 个 Lean 模块、90 条定理声明（含辅助引理）。[全部 173 个模块从源码编译通过](lean/products-verification.txt)，[1,192 条声明的公理依赖](lean/products-axioms.txt)已检查，[30 个新增模块的内核回放](lean/products-kernel.txt)通过。在本目录执行以下命令可快速复核，完整 Lean 验证见[说明](lean/PRODUCTS.md)。

~~~bash
cd lean
sha256sum -c products-SHA256SUMS
python3 -B audit_products.py
~~~

## 存档 · U4 第二十版

[两边一起筛，损失只算一次](lean/PEELING.md) · [筛选规则](lean/GoldbachPeelLoop.lean) · [主定理](lean/GoldbachPeelReduction.lean) · [最终归约](lean/GoldbachPeelRemaining.lean) · [Goldbach.tech 题目](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 本版证明了一个可反复应用的判据。任取合格替换中的删除子集 $S$。以 $S$ 和新增集合中[指定区间内的半素数](lean/PEELING.md)为初始两列，逐轮同时去掉无法在两边继续分组的元素。记第 $i$ 轮后的集合为 $S_i,T_i$，则对每个轮数 $i$ 都有

$$
|S|\le\min\{|S_i|,|T_i|\}+K_{C,b}\frac{N(\log\log N)^2}{(\log N)^3}.
$$

这里 $C$ 是原题的检验指数，$b$ 控制每个余数类所需的第二层素数个数。固定参数后，误差与轮数无关。若任一轮有一列降到目标量级，原集合就达到同一量级的上界。[最大保留集合](lean/GoldbachPeelFixed.lean)在有限轮后得到。仍需排除两边一直保留大量元素的情形。一般上界与目标仍相差 $\log N/\log\log N$。

[同一张排除表下的差值估计](lean/GoldbachMaskCompare.lean)和[所有未标记余数类的两层覆盖](lean/GoldbachMaskStrong.lean)是证明的关键。新增 29 个 Lean 模块和 90 条定理声明，包含辅助引理。完整复核链有 143 个模块、1,102 条声明。在本目录运行

~~~bash
cd lean
sha256sum -c peeling-SHA256SUMS
python3 -B audit_peeling.py
~~~

[复核脚本](lean/verify_peeling.py) · [有限检查](lean/peeling-checks.json) · [公理清单](lean/peeling-axioms.txt) · [内核回放](lean/peeling-kernel.txt) · [编译记录](lean/peeling-verification.txt)

## 存档 · U4 第十九版

[两层余数覆盖与重复配对](lean/BRANCHES.md) · [每个余数类的保证](lean/GoldbachBranchTree.lean) · [按元素计的例外总量](lean/GoldbachMassRows.lean) · [共同配对](lean/GoldbachBranchPacking.lean) · [等价归约](lean/GoldbachBranchRemaining.lean) · [Goldbach.tech 题目](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 记 $L=\log N$、$\ell=\log L$、$F=N\ell^2/L^3$、$X=\lfloor N^{1/16}\rfloor$、$t=\lfloor N^{1/512}\rfloor$。对合格替换，可预先选出一批被删素数 $V\subseteq D$，损失至多 $26F$。固定非负整数 $k,b$，任取 $U\subseteq D$。用[正文第 2、3 节](lean/BRANCHES.md)的常数，若

$
|U|>\max\{A_C(k,b),2B_C(k)+26\}F ,
$

则 $S=U\cap V$ 同时满足以下要求。

- 超过 $L^k$ 个素数 $L^{k+1}<p\le t$ 满足 $p\nmid N$，而且其每个非零余数类都能继续选超过 $b$ 个奇素数 $q\le t$、$q\ne p$。对每个非零余数 $u\bmod q$，相应双重同余类中 $S$ 的元素都超过 $N/(L^3(p-1)(q-1))$ 个。
- 对任一素数 $p\le t$，超过一半的元素所在的类能选超过 $L^k$ 个 $q$，还可要求 $q>L^{k+1}$ 且 $q\nmid pN$。这些选择可随第一层余数类改变。
- 在每个上述双重同余类里，超过一半的元素各有至少 $X^3/2$ 个不同的同余新增半素数伙伴，两个素因子都落在[指定区间](lean/BRANCHES.md)内。所有类使用同一套预先选好的配对。

[剩余任务](lean/GoldbachBranchRemaining.lean)是控制在每个至少占一半的子集中都表现出这些性质的情形，还需保留前面各版的分布和配对条件。一般上界与 U4 目标仍相差 $L/\ell$。

本版新增 20 个 Lean 模块和 74 条定理声明，含辅助引理。完整复核链共 114 个模块、1,012 条声明。在本目录运行

~~~bash
cd lean
sha256sum -c branches-SHA256SUMS
python3 -B audit_branches.py
~~~

[复核脚本](lean/verify_branches.py) · [有限检查](lean/branches-checks.json) · [公理清单](lean/branches-axioms.txt) · [内核回放](lean/branches-kernel.txt) · [源码编译记录](lean/branches-verification.txt)

## 存档 · U4 第十八版

[大删除集必须覆盖哪些余数](lean/FILTERS.md) · [次数下界](lean/GoldbachFreeRich.lean) · [分组估计](lean/GoldbachFreeInverse.lean) · [等价归约](lean/GoldbachFreeRemaining.lean) · [Goldbach.tech 题目](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 设 $L=\log N$、$\ell=\log L$、$F=N\ell^2/L^3$。本版证明，对每个固定非负整数 $k$，若合格替换中的某个删除子集超过[显式给出的常数](lean/FILTERS.md)乘以 $F$，就有超过 $L^k$ 个素数 $p$ 满足

$$
L^{k+1}<p\le N^{1/512},\qquad p\nmid N .
$$

对其中每个 $p$ 的**每个非零余数类**，该子集落在其中的元素个数都超过

$$
\frac{F}{\ell(p-1)}+\frac{F\log p}{Lp}.
$$

[按余数分组的筛法](lean/GoldbachFreeSieve.lean)允许先观察各组，再独立选取要排除的余数。固定一个不超过 $\lfloor N^{1/16}\rfloor^3$ 的正整数模数后，各组共用的误差预算为 $11N/L^4$。[尚未解决的情形](lean/GoldbachFreeRemaining.lean)要求每个至少占一半的剩余子集均具有上述覆盖性质，并且所有允许的分组都超过给定的代价上限。一般上界仍与 U4 目标相差 $L/\ell$。

本版新增 13 个 Lean 模块、69 条定理声明，包含辅助引理。完整复核链共 94 个模块、938 条声明。在本目录运行

~~~bash
cd lean
sha256sum -c filters-SHA256SUMS
python3 -B audit_filters.py
~~~

[复核脚本](lean/verify_filters.py) · [有限检查](lean/filters-checks.json) · [公理清单](lean/filters-axioms.txt) · [内核回放](lean/filters-kernel.txt) · [源码编译记录](lean/filters-verification.txt)

## 存档 · U4 第十七版

[直到平方根的同时配对](lean/PACKING.md) · [配对定理](lean/GoldbachRootPacking.lean) · [最终等价归约](lean/GoldbachRootRemaining.lean) · [复核脚本](lean/verify_packing.py) · [Goldbach.tech 题面](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 对任一合格替换，本版证明从模数 1 到 $\lfloor\sqrt N\rfloor$ 可以同时把被删素数与同余的新增半素数配对。各轮之间不重复使用同一对元素。每个模数单独漏掉的删除至多为 $671N/(\log N)^4$。

记 $X=\lfloor N^{1/16}\rfloor$。当 $qX\le\sqrt N$ 时，配对还保留补数的小素因子及其重数。这一范围包括 $1\le q\le X^7$。此前的[联合配对](lean/GoldbachProfile.lean)做到 $q\le X$。

[加权覆盖判据](lean/GoldbachRootCost.lean)利用不同模数不能重复使用同一条边的性质计数。[剩余任务](lean/GoldbachRootRemaining.lean)是控制仍然有大量不同配对、分布分散且缺少低代价覆盖的可恢复删除。一般删除量上界还未达到官网要求。

本版新增 19 个 Lean 模块和 73 条定理声明，含辅助引理。完整复核链共 81 个模块、869 条声明。在本目录运行

~~~bash
cd lean
sha256sum -c packing-SHA256SUMS
python3 -B audit_packing.py
~~~

[有限检查](lean/packing-checks.json) · [公理清单](lean/packing-axioms.txt) · [内核回放](lean/packing-kernel.txt) · [源码编译记录](lean/packing-verification.txt)

---

## 存档 · U4 第十六版

[逐项选择模数的判据与证明](lean/CHOICES.md) · [最终等价归约](lean/GoldbachChoiceRemaining.lean) · [重编译脚本](lean/verify_choices.py) · [公理清单](lean/choices-axioms.txt) · [Goldbach.tech 题面](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 本版证明，同一集合中不同元素可以分别选择模数和用于观察补数的小素数表。这样能识别分散在不同同余类中的集中现象。

令 $L=\log N$、$\ell=\log L$、$F=N\ell^2/L^3$。对合格替换的任意 $U\subseteq D\cup A$，若 $|U|\ge F$，则

$$
|U|\exp J\ll_C N\ell/L^2 .
$$

$J$ 是逐项选择后的平均对数概率比。每个选择都在整个 $U$ 上计算频率，允许的模数满足 $1\le q\le N^{1/16}$ 和 $\tau(q)\le L^{16}$。只要 $J\ge\ell-\log\ell$ 就有 $|U|\ll_C F$。选择范围和[算例](lean/CHOICES.md)见研究说明。

[共同例外集](lean/GoldbachCommonSet.lean)的误差只需计算一次。这也使[加权覆盖](lean/GoldbachCommonCover.lean)可以去掉各函数上界之和的限制。另一条[同余类并集估计](lean/GoldbachClassUnion.lean)允许模数达到 $N^{1/8}$ 且约数个数不超过 $L^{22}$。仍需控制得分低且不能低代价覆盖的可恢复删除。

本版新增 16 个 Lean 模块、68 条定理声明，含辅助引理。完整复核链共 62 个模块、796 条声明。在本目录运行

~~~bash
cd lean
sha256sum -c choices-SHA256SUMS
python3 -B audit_choices.py
~~~

[有限检查](lean/choices-checks.json) · [Lean 内核回放](lean/choices-kernel.txt) · [从源码重编译的输出](lean/choices-verification.txt)

---

## 存档 · U4 第十五版

[余数与小素因子的联合分布](lean/PATTERNS.md) · [最终等价归约](lean/GoldbachPatternRemaining.lean) · [重编译脚本](lean/verify_patterns.py) · [公理清单](lean/patterns-axioms.txt) · [Goldbach.tech 题面](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍开放。** 在第十四版的约数上界之外，本版考察原数模 $q$ 的余数与补数有哪些小素因子。这可以识别单独看两边的频率时看不到的关联。

令 $L=\log N$、$\ell=\log L$、$F=N\ell^2/L^3$。对每个合格替换、任意 $U\subseteq D\cup A$ 且 $|U|\ge F$，本版证明

$$
|U|\exp I_{q,W}(U)\ll_C \frac{N\ell}{L^2}.
$$

$I_{q,W}$ 度量联合分布相对于独立参考模型的偏离程度，模数和素数范围见[研究说明](lean/PATTERNS.md)。若 $I_{q,W}(U)\ge\ell-\log\ell$，则 $|U|\ll_C F$。本版也给出了用多个模数分别覆盖不同元素的充分条件。仍需控制约数较少、联合分布分散且不满足覆盖条件的可恢复删除。

本版新增 14 个 Lean 模块和 61 条定理声明，含辅助引理。复核链共 46 个模块、728 条声明。下方保留以前版本及各自的验证记录。在本目录运行

~~~bash
cd lean
sha256sum -c patterns-SHA256SUMS
python3 -B audit_patterns.py
~~~

[有限检查](lean/patterns-checks.json) · [Lean 内核回放](lean/patterns-kernel.txt) · [从源码重编译的输出](lean/patterns-verification.txt)

---

## 存档 · U4 第十四版

[补数的约数上限与剩余问题](lean/MOMENTS.md) · [Lean 归约入口](lean/GoldbachRemaining.lean) · [重编译脚本](lean/verify_moments.py) · [公理检查](lean/moments-axioms.txt) · [Goldbach.tech 题面](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**现行 U4 仍开放。** 对充分大的偶数 $N$，记 $L=\log N$、$\ell=\log L$。对每个满足原条件的替换，已证明

$$
\#\left\{n\in D\cup A:\tau(N-n)\ge\frac{L^{e\log 2}}{\ell^{\log 2}}\right\}
\ll_C \frac{N\ell^2}{L^3}.
$$

这里 $\tau$ 表示正约数个数。现在只需控制约数个数低于该分界的可恢复删除。分界小于 $L^{1.89}$，此前归约使用 $L^4$。这项估计没有额外覆盖条件或零点假设。约数少的补数对应多少删除，仍缺统一上界。

本次增加 20 个 Lean 模块、85 条定理声明，包含辅助引理。第十四版的复核链只需其中的新增模块和 12 个既有模块，共 667 条声明。它用独立的核对清单，保留下方第十三版的笔记、源码和验证记录。在本目录可运行

~~~bash
cd lean
sha256sum -c moments-SHA256SUMS
python3 -B audit_moments.py
~~~

[详细编译说明](lean/MOMENTS.md#4-如何复核) · [有限检查](lean/moments-checks.json) · [Lean 内核回放](lean/moments-kernel.txt) · [从源码重编译的输出](lean/moments-verification.txt)

---

## 存档 · U4 第十三版 · 部分覆盖和每对只取一个素数

[完整笔记](note.md) · [Lean 研究源码与重编说明](lean/README.md) · [本地复核清单](verification.json) · [原项目研究 PR #16369](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/16369) · [Goldbach.tech 题目](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**现行 U4 仍未解决。** 本目录单独保存筛法路线的研究结果，与本仓库原有的图灵机实验分开。笔记同[原项目分支的固定版本](https://github.com/STARDUSTLC666/pequalnp-proofs/blob/fc62cc13148e8f0706990a7922f8838817a89128/research/notes/goldbach-u4-free-deletions.md)逐字一致。

## 这次推进了什么

令 $N$ 为偶数，$L=\log N$，$\ell=\log L$。从小于 $N$ 的素数集中删去 $D$，加入同样多的合数 $A\subseteq[2,N)$，要求没有两个元素相加为 $N$，包括两个相等的元素。对所有模数 $q\le\sqrt N$ 的狄利克雷特征 $\chi$，还要求

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le \sqrt N L^C.
$$

U4 要求每个固定 $C\ge0$ 在所有充分大的偶数上满足统一上界 $|D|\ll_C N\ell^2/L^3$。

**无条件的部分结果**　对两侧各选一张素数表，表项在 $(L,32L]$ 内且不整除 $N$。一个元素的补数只要被任一表项整除，就算覆盖一次。若两张表的长度之积至多为 $L$，且至多共用三项，则两侧各覆盖 $1/2+b/\ell$ 的比例就能得到目标量级，$b>0$ 固定。允许两侧覆盖率不同的计数不等式见[式 (28)](note.md#各覆盖一半离容量上界还有多远)。

**有条件的分界**　将上述比例降至 $1/2+1/\ell^2$。对于式 (5) 附加了位置、素因子与补数条件的替换，在本原非主特征零点假设下，证明这个受限容量上界等价于证明所有充分大的偶数都有素数表示。可取任意固定 $C>0$，也可取 $C=\ell^{-1/4}$。详见式 (33)。

**已有表示时**　例如 $10=3+7=5+5$，删掉 7 和 5 就能消除这两种表示。对一般 $N$，每对只删较大的一端就能达到最小的端点删除数。利用这一点，若另一类允许已有表示的受限容量上界和前述零点假设都成立，则对每个固定 $0<\eta<1$，充分大偶数的有序表示数超过 $(1-\eta)\sqrt N L^C$。两项前提都保留在[式 (35)](note.md#每对只删一个端点表示数能推到哪里)。

## 复核公开部分

在这个目录使用 Python 3.10 或更高版本，只需标准库。

~~~bash
python3 -B audit_half.py
~~~

脚本重新计算并对照 [half-checks.json](half-checks.json)。这组有限检查独立于 Lean。它只验证组合计数，无法判定渐近起点、全部特征不等式或零点位置。

| 检查 | 规模 | 范围 |
| --- | ---: | --- |
| 两侧拆表与覆盖提高 | 57,600 | 14,400 对小型输入，每对检查四档共同项预算 |
| 每对删一个端点 | 36,324 | 偶数 4 至 80 的全部表示端点子集，含对角表示 |
| 两侧基数修正 | 612,535 | 枚举整数误差，在并集大小的两个端点检查代价 |
| 同一个新增数去重 | 35,072 | 有限替换与小除数表，逐组比较新旧漏项 |

[verification.json](verification.json) 记录了题面、94 份本地 Lean 源码及公理检查日志的 SHA-256，另列 19 个新模块的 59 条定理声明。全部 1,195 条声明含历版结果和辅助引理。Lean 4.36.0 本地重编使用了 317 个已核对源码的上游模块，新增模块另经 `leanchecker` 重放。公理检查只出现 `propext`、`Classical.choice`、`Quot.sound`，定理的显式数学前提仍然有效。

## 完整证明和脚本在哪里

[lean/](lean/) 内包含 94 份研究源码、[主验证脚本](lean/verify_half.py)、上游源码摘要、有限检查及本地验证日志。完整重编步骤见 [lean/README.md](lean/README.md)。建议从 [GoldbachAbove.lean](lean/GoldbachAbove.lean) 的无条件上界、[GoldbachBoundary.lean](lean/GoldbachBoundary.lean) 的条件分界和 [GoldbachAbundance.lean](lean/GoldbachAbundance.lean) 的条件推论开始。官网私密题解未上传。本分支仅为研究归档，主分支保留原来的图灵机研究。

在本目录运行以下命令可以核对笔记、有限检查与每个研究模块的摘要。

~~~bash
python3 - <<'PY'
from pathlib import Path
import hashlib, json

report = json.loads(Path('verification.json').read_text(encoding='utf-8'))
files = dict(report['visible_files'])
for source in report['source_hashes']:
    files['lean/' + source['file']] = source['sha256']
for name, expected in files.items():
    actual = hashlib.sha256(Path(name).read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit('Digest mismatch for ' + name)
    print(name, actual)
PY
~~~
