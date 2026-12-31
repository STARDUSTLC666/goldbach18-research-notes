# U4 第十七版 · 直到平方根的同时配对

[Goldbach.tech 题目](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [第十六版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/89988b7c35694fd500bd2f39ee68363a1610533f/research/u4-capacity/lean/CHOICES.md) · [主定理](GoldbachRootPacking.lean) · [等价归约](GoldbachRootRemaining.lean) · [复核脚本](verify_packing.py)

**U4 仍开放。** 本版证明，若一组合格替换存在，就可以给官网检验范围内的**每个模数**同时安排一份配对。每份配对几乎覆盖全部删除，任何一对删除与新增元素在所有模数中至多使用一次。这里的“几乎”由下文的绝对误差给出。小于误差的集合可能一条边也没有。

这个必要条件约束了分布分散的情形。即使单看一个模数总能找到候选，也要检查不同模数能否分到足够多的不同配对。第 2 节给出相应的计数判据。第 4 节说明还缺哪一步。

## 1. 题设与结果

固定 $C\ge0$，令 $N$ 为充分大的偶数。从小于 $N$ 的素数中删去集合 $D$，加入同样多的合数 $A\subseteq[2,N)$。替换后不允许有两个元素的和为 $N$，包括使用同一个元素两次。对每个 $1\le q\le\sqrt N$ 和模 $q$ 的每个狄利克雷特征 $\chi$，要求

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|
\le B=\sqrt N(\log N)^C .
$$

称这样的替换为合格替换。使用自然对数，记

$$
L=\log N,\quad \ell=\log L,\quad F=\frac{N\ell^2}{L^3},\quad
E_0=\frac N{L^5},\quad X=\left\lfloor e^{L/16}\right\rfloor,\quad
y=\left\lfloor e^{L/(576\ell)}\right\rfloor.
$$

[原命题](GoldbachCertificates.lean)要求 $|D|\ll_C F$。令 $A_*$ 为 $A$ 中能写成两个素数之积且两个因子都严格介于 $\sqrt N/L^{C+5}$ 和 $\sqrt N L^{C+5}$ 之间的元素。记 $s_y(x)$ 为正整数 $x$ 的所有不超过 $y$ 的素因子按重数相乘的结果，空积为 1。

**同时配对定理。** 令 $Q=\{1,\ldots,\lfloor\sqrt N\rfloor\}$。[RootPacking.simultaneous 和 meaning](GoldbachRootPacking.lean) 证明存在一族集合 $P_q\subseteq D\times A_*$，同时满足

- 每个 $P_q$ 是匹配。固定 $q$ 时，左右两端的元素都不会重复。
- 若 $(d,a)\in P_q$，则 $d\equiv a\pmod q$。若另有 $qX\le\sqrt N$，还满足 $s_y(N-d)=s_y(N-a)$，包括每个小素因子的重数。
- 对不同的 $q,r\in Q$，有 $P_q\cap P_r=\varnothing$。同一个删除可以在不同轮出现，但它的配对对象必须各不相同。
- 对每个 $q\in Q$ 分别有

$$
|D|-|P_q|\le E=671LE_0=\frac{671N}{L^4}.
$$

此处没有对 $\tau(q)$ 加限制。结论同时适用于素数模、合数模和模数 1。原来的联合配对只做到 $q\le X$。现在 $q\le X^7$ 都满足 $qX\le\sqrt N$。在更大的模数上，定理始终保留余数相同的要求，超出 $qX\le\sqrt N$ 后不保证小素因子相同。

**逐个删除看。** 在整族匹配选好之后，可任选非空 $I\subseteq Q$。[RootRows.loss 和 partners](GoldbachRootRows.lean) 证明除了至多 $671N/L^3$ 个删除，每个 $d$ 都在至少 $(1-1/L)|I|$ 个模数下有配对，且对应不同的 $a\in A_*$。对固定 $I$，把各轮缺席个数相加至多得 $|I|E$，再给每个缺席超过 $|I|/L$ 的删除计费即可。例外集合可以依赖 $I$。

## 2. 对分散集合的计数判据

给定 $U\subseteq D$ 和非空 $I\subseteq Q$。如果 $d\in U$、$a\in A_*$，且两者符合第 1 节在模 $q$ 下的余数与小素因子条件，就称 $(d,a)$ 在该模数下可选。此处要检验**所有可选对**，不需要先找到主定理的匹配。

任选三类非负权重 $x_q(d),y_q(a),z(d,a)$。若每个 $q\in I$ 和每个在该模数下可选的 $(d,a)$ 都满足

$$
x_q(d)+y_q(a)+z(d,a)\ge1,
$$

定义总代价

$$
W=\sum_{q\in I}\left(\sum_{d\in U}x_q(d)+\sum_{a\in A_*}y_q(a)\right)
  +\sum_{(d,a)\in U\times A_*}z(d,a).
$$

[RootCost.fractional](GoldbachRootCost.lean) 得到

$$
|I|\,|U|\le W+|I|E .
$$

证明时只需对第 1 节的 $P_q$ 中左端落在 $U$ 的边求和。每一轮分别使用一次匹配性质，控制 $x_q$ 和 $y_q$。各轮之间没有重复边，所以最后一项 $z$ 的总和只需计算一次。

[RootReduction.sharp 和 discount](GoldbachRootReduction.lean) 给出两个推论。

1. 若 $W\le |I|F$，则 $|U|\le672F$。
2. 若存在固定 $\delta>0$ 使 $W\le(1-\delta)|I|\,|U|$，则 $|U|\le671N/(\delta L^4)$。

例如只给不同的可选对赋权 1，其他权重皆为 0，则 $W$ 恰好是跨越 $I$ 的可选对并集大小。这可识别很多模数都要争用同一批配对的情况。若某一轮的候选都指向少量新增数，也能改用 $y_q$ 计费。

## 3. 如何一直做到平方根

### 先把计数误差按平方求和

写 $\Delta_q(r)=|D(q,r)|-|A(q,r)|$，括号表示特定余数类。[CharacterEnergy.identity 和 units](GoldbachCharacterEnergy.lean) 用特征正交性证明

$$
\sum_{\substack{0\le r<q\\(r,q)=1}}\Delta_q(r)^2\le B^2 .
$$

做法是将一个特征及其逆特征的两份计数差相乘，再对所有特征求和。正交性消去不同既约余数之间的交叉项。主特征又给出两侧非既约元素个数之差至多为 $B$。删除侧只有整除 $q$ 的素数才属于这一类，个数至多为 $q$。由 $q\le\sqrt N\le B$，[WholeEnergy.squared](GoldbachWholeEnergy.lean) 和 [RootTransfer.energy、variation](GoldbachRootTransfer.lean) 给出

$$
\sum_{r<q}\Delta_q(r)^2\le B^2+(B+2q)^2\le10B^2,\qquad
\sum_{r<q}|\Delta_q(r)|\le4\sqrt q\,B .
$$

所以绝对值不超过 1 的任意 $q$ 周期实权重在两侧的和之差也至多为 $4\sqrt q\,B$。对所有余数类分别使用逐点误差再相加会损失一个更大的因子 $q$。

### 同时保留余数和补数中的小素数幂

对联合标签 $(n\bmod q,s_y(N-n))$ 的任意绝对值不超过 1 的函数，使用[此前的莫比乌斯展开](GoldbachProfile.lean)，只保留 $m\le X$ 的项。第 $m$ 项以 $qm$ 为周期，绝对值至多为 $\tau(m)\le m$。当 $qX\le\sqrt N$ 时，每项都可以用上面的估计，总转移代价至多

$$
4N^{1/4}B X^2\le2E_0
$$

对充分大的 $N$ 成立。[LongProfile.transfer](GoldbachLongProfile.lean) 加上两侧各至多 $132E_0$ 的截断误差，得到 $266E_0$。扣除 $A\setminus A_*$ 后，[LongMatching.variation](GoldbachLongMatching.lean) 给出联合标签计数差绝对值之和至多 $268E_0$。

若只需要 $qX\le\sqrt N$ 的模数，[LongPacking.simultaneous](GoldbachLongPacking.lean) 已可安排同一列表上的配对。列表可以重复指定模数，长度 $h$ 只需满足 $2h\sqrt N\le E_0$。这个条件容纳 $X^7$ 项，却容纳不了所有 $\lfloor\sqrt N\rfloor$ 项。扩大到全部模数需要下一步。

### 每轮准备多份候选匹配

取 $k=X^7$。对每个模数先单独做匹配。保留小素数幂时，[LongMatching.plentiful](GoldbachLongMatching.lean) 保证每个保留下来的删除，在其标签内至少有 $E_0/(q\,s_y(N-d))\ge E_0/\sqrt N\ge2k$ 个候选对象。只需匹配余数时，[RootResidues](GoldbachRootResidues.lean) 先用带虚拟位置的 Hall 定理配对，再由 [RootOptions.trim](GoldbachRootOptions.lean) 去掉新增侧不足 $2k$ 个对象的余数类，额外损失至多 $2kq\le E_0$。

[RootMenu.supply](GoldbachRootMenu.lean) 在每个模数内反复使用 Hall 定理，每次避开此前已用过的边，得到 $k$ 份**边互不相交**的候选匹配 $F_{qi}$，每份都至少含有 $|D|-670LE_0$ 条边。不同模数的候选集合仍可能重叠。

### 控制跨模数的重复

下述有限组合引理不需要素数假设。设共有 $m$ 轮，每轮有 $k>0$ 个内部边不重叠的选项，每个选项最多有 $b$ 条边。令 $U_r=\bigcup_i F_{ri}$，假设每条边最多属于 $t\ge1$ 个这样的 $U_r$。若

$$
20m(bt)^2\le(k\varepsilon)^2,\qquad \varepsilon\ge0,
$$

则每轮都能选一份，分别删去至多 $\varepsilon$ 条边，使各轮保留部分两两不交。证明见 [PackingEnergy](GoldbachPackingEnergy.lean)、[PackingMenu](GoldbachPackingMenu.lean)、[PackingStable](GoldbachPackingStable.lean) 和 [PackingSelection](GoldbachPackingSelection.lean)。

具体地，设已处理轮次集合为 $J$，已保留的边的并集为 $Z$。对每一轮 $r$ 记

$$
u_r=|Z\cap U_r|,\qquad
v_r=\sum_{q\in J}\sum_i |F_{qi}\cap U_r|.
$$

维护 $|Z|\le |J|b$ 和下列不等式

$$
k\sum_r u_r^2\le4\sum_r u_r v_r+k|J|b^2t.
$$

加入新一轮 $q$ 时，选择一个选项，使两项代价都不超过各自平均值的两倍。第一项是与 $Z$ 的重叠数，第二项是 $\sum_r u_r|F_{qi}\cap U_r|$。对每项而言，严格超过平均值两倍的选项少于一半，故能同时做到。删去与 $Z$ 重叠的边后，新增量 $c_r$ 满足 $\sum_r c_r^2\le b^2t$。展开 $(u_r+c_r)^2$，第二项代价的界正好控制交叉项。

同轮各选项不交，所以 $v_r\le kbt$，并且 $\sum_r u_r\le |J|bt$。由上式得 $u_q^2\le5m(bt)^2$。第一项代价的平均值是 $u_q/k$，故新一轮至多损失 $2u_q/k\le\varepsilon$。这一步对每一轮分别成立。

对原问题取 $m=\lfloor\sqrt N\rfloor$、$b=N$、$t=N^{1/6}$、$\varepsilon=E_0$。每条边 $(d,a)$ 满足 $d\ne a$，凡是能使用它的模数都整除 $|d-a|$。第八次约数矩给出

$$
\tau(|d-a|)^8\le N(1+L)^{255},
$$

从而对充分大的 $N$ 有 $\tau(|d-a|)\le t$。[RootLengths.overlap 和 margin](GoldbachRootLengths.lean) 验证了重叠界和所需参数不等式。最后每轮的总损失至多 $670LE_0+E_0\le671LE_0$。

## 4. 仍需证明的命题

沿用[第十六版的等价归约](GoldbachChoiceRemaining.lean)。[TauReduction.residual](GoldbachTauReduction.lean) 中的集合 $Z$ 由可恢复删除组成。这些 $d$ 的补数既非素数也不在 $A$，并满足

$$
\tau(N-d)<\frac{L^{e\log 2}}{\ell^{\log 2}}
$$

及此前的素数表、区间等限制。保留上一版对 $Z$ 的得分和覆盖限制，所有特征检验仍施加在原替换上。

选一族第 1 节的匹配，再任选两个非空模数集 $I,J\subseteq Q$。从 $Z$ 中只保留在 $I$ 和 $J$ 内缺席比例都不超过 $1/L$ 的元素，得到 $V$。例如可取全体模数和 $1$ 到 $X^7$ 的模数，分别要求每个保留元素有很多不同的同余配对和很多保留小素因子信息的配对。

[RootReduction.retained 和 alternative](GoldbachRootReduction.lean) 给出

- $|Z|\le |V|+1342F$。
- 若存在 $U\subseteq V$ 且 $2|U|\ge |V|$，并能在某个非空模数集 $I'\subseteq Q$ 上找到第 2 节所述的覆盖，总代价至多 $|I'|F$，则 $|V|\le1344F$。

[RootRemaining.exact_remaining](GoldbachRootRemaining.lean) 对每个固定的权重上限 $H\ge0$ 和整数 $k_0\ge1$，证明原版 U4 与下述剩余任务双向等价。按此前量词选择素数表后，在旧限制全部成立时，只需选出一族合格匹配和两个非空模数集，使得在上述低代价覆盖不存在的情况下仍可统一控制 $|V|\ll F$。上界常数可依赖固定参数。正向可直接用 $V\subseteq Z$，反向用上面两条估计补回丢弃的元素。

**目前缺口。** 同时配对定理给出的是大规模替换必须满足的结构条件。尚未证明具有这种结构、得分低又缺少低代价覆盖的剩余集合必然足够小。此前一般上界 $O_C(N\ell/L^2)$ 与目标仍差因子 $L/\ell$。模数范围扩大不能直接换算为删除量上界的改善。本版没有证明 U4 或强哥德巴赫猜想。

## 5. 有限检查与复核

[独立检查脚本](audit_packing.py) 和 [结果记录](packing-checks.json) 包含以下内容。

- 对 $N=128$ 的合格替换 $D=\{5,19,23,31,61\}$、$A=\{9,33,35,51,63\}$，检查 11 个模数、42 个狄利克雷特征和 4,094 个余数子集。因为 $|D|+|A|\le\sqrt{128}$，所有特征检验在 $C=0$ 时已由三角不等式保证。脚本另用复数浮点计算核对正交恒等式。
- 这个例子中，删除 31 在模 5 和模 10 下的唯一同余候选都是 51。逐轮分开看有两个选择机会，合在一起只有一条不同的边。这里按整个 $A$ 算候选，只展示重复现象，不在小 $N$ 上应用渐近定理。
- 手选小参数检查 19,380 次整除关系和 5,865 次莫比乌斯反演。在四组合成数据上遍历 966 种轮次顺序，检查 5,538 次选择时的两个代价和平方和界。另在独立小图上以有理数检查 945 组加权覆盖。这些有限检查不替代 Lean 证明。

**题面。** 2026 年 12 月 31 日通过 Goldbach 官方命令行核对，U4 的状态为开放。[SemiprimeReduction.Published](GoldbachCertificates.lean) 中原题表达式的 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。本版只作为研究成果发布，未作为完整题解提交。

**本地复核。** 在本目录用 Python 3.11 或更新版本运行

~~~bash
sha256sum -c packing-SHA256SUMS
python3 -B audit_packing.py
~~~

完整编译使用 Lean 4.36.0 与 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已经安装依赖的 [Lake 项目](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08448dac710a863aaefa784b2b31b7838b6d70f4/lean) 根目录执行以下命令，换成实际解压路径。

~~~bash
python3 -B /path/to/Goldbach-Packing/verify_packing.py --kernel
~~~

脚本核对版本、清单和题面，按依赖顺序编译 81 个模块，逐一检查 869 条定理声明的公理依赖，另对 19 个新模块运行 `leanchecker`。其中新增 73 条声明，含辅助引理。本次[编译记录](packing-verification.txt)分为原有 62 个模块和新增 19 个模块两个阶段，使用同一隔离目录。[公理清单](packing-axioms.txt)只出现 `propext`、`Classical.choice` 和 `Quot.sound`。另附[内核回放记录](packing-kernel.txt)与[文件清单](packing-SHA256SUMS)。
