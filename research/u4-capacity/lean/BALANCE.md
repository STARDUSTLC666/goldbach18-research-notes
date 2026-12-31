# U4 第二十三版 · 两列在所有筛选轮次中的余数分布

[Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [原集合上界](GoldbachBalanceOriginal.lean) · [跨轮结论](GoldbachBalanceCoverage.lean) · [等价归约](GoldbachBalanceRemaining.lean) · [复核脚本](verify_balance.py) · [第二十二版](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/8e66ddb811ed15802d346256e75b6c1b6b55dadc/research/u4-capacity/lean/DEFICITS.md)

**U4 仍开放。** 本版证明，若一个候选删除子集大到超过指定的目标量级，则对几乎所有指定范围内的素数，两列在每一轮都必须接近均匀分布。我们可以对两列、所有轮次、所有非零余数的子集同时使用同一份例外素数名单。仍须给出满足这些约束的候选集合的规模上界。

## 一、问题和记号

固定 $C\ge 0$。对充分大的偶数 $N$，从小于 $N$ 的素数里删去集合 $D$，补入同样多的合数 $A\subset[2,N)$。新集合中任何两数相加都不等于 $N$，包括同一个数用两次。假定每个 $1\le q\le\sqrt N$ 和每个模 $q$ 的狄利克雷特征 $\chi$ 都满足

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le \sqrt N\,(\log N)^C.
$$

记

$$
L=\log N,\quad \ell=\log L,\quad F=N\ell^2/L^3,\quad V=N\ell/L^2,\quad
Z=\lfloor\exp(L/(1024\ell))\rfloor,\quad X=\lfloor\exp(L/16)\rfloor.
$$

[U4 原命题](GoldbachCertificates.lean)要求对每个这样的替换证明 $|D|\ll_C F$。当前一般上界是 $O_C(V)$，两者相差因子 $L/\ell$。下文给出的常数没有优化，也没有计算定理开始适用的 $N$。

## 二、从单个余数类到整个分布

对于非空有限集 $T$ 和素数 $p$，设 $u_r$ 是 $T$ 中余数为 $r$ 的元素占比，$v=1/(p-1)$。目标分布在非零类上均匀，在零类的质量为零。其总变差为

$$
d_p(T)=\sum_{r=1}^{p-1}(v-u_r)_+,\qquad
x_+=\max(x,0).
$$

这里分母是整个 $|T|$，含能被 $p$ 整除的元素。对任意非零余数子集 $R$，[BalanceEvents.bound](GoldbachBalanceEvents.lean) 给出

$$
\left|\frac{|\{n\in T:n\bmod p\in R\}|}{|T|}-\frac{|R|}{p-1}\right|\le d_p(T).
$$

例如，模 3 的两个非零类人数为 9 和 11。上一版只计算人数不超过均分值四分之一的类，这里没有这种类。本版测得 $d_3=1/20$。这个例子只说明指标的区别，单个这样的素数不足以触发下面的累计上界。

取任意 $U\subseteq D$ 或 $U\subseteq A$，按模 $m$ 分组，其中 $1\le m\le X^2$，约数个数 $\tau(m)\le L^{22}$。对每个非空组 $T$，计算

$$
J_m(T)=\sum_{\substack{p\le Z\\p\ {\rm prime},\ p\nmid m}}
       (d_p(T)-1/L)_+^2.
$$

**原集合上的计数定理。** [BalanceOriginal.tail](GoldbachBalanceOriginal.lean) 证明，所有满足 $J_m(T)\ge32\log(L/\ell)$ 的同余类合计至多含 $K_C F$ 个元素，其中

$$
a_C=6(2(C+264)+12),\qquad K_C=4\cdot2048\,a_C+32.
$$

这个界对每个允许的 $m$ 分别成立。不同 $m$ 的坏组不能直接取并集后沿用同一上界。取 $m=1$ 就得到 $|U|>K_CF$ 时 $J_1(U)<32\log(L/\ell)$。判据只用原集合的计数，可直接核对。

## 三、同一批素数同时约束所有轮次

沿用 [PeelLoss.start](GoldbachPeelLoss.lean) 和 [PeelLoop.run](GoldbachPeelLoop.lean)。给定 $S\subseteq D$ 和非负整数 $b$，左列从 $S$ 开始，右列从 $A$ 中素因子落在指定区间的半素数开始。每轮按两列共同覆盖的余数类删去未达标的元素，记第 $i$ 轮为 $(S_i,T_i)$。规则和稳定轮次见 [PeelLoop](GoldbachPeelLoop.lean) 与 [PeelFixed](GoldbachPeelFixed.lean)。

令 $B_{C,b}=$ [PeelReduction.cost](GoldbachPeelReduction.lean) $+K_C+1$。若 $|S|>B_{C,b}F$，则 [BalanceCoverage.coverage](GoldbachBalanceCoverage.lean) 证明存在一个素数集合 $E\subseteq\{p:p\le Z\}$，满足

$$
|E|\le256L^5,\qquad
L\,|E|<\pi(z)\quad\text{对所有整数 }L^8\le z\le Z.
$$

这里 $\pi(z)$ 为不超过 $z$ 的素数个数，并已证明充分大的 $N$ 有 $L^8\le Z$。每个 $p\le Z$ 且 $p\notin E$ 的素数、每个 $R\subseteq\{1,\ldots,p-1\}$、任意两个轮次 $i,j$ 都满足

$$
\left|\frac{|\{s\in S_i:s\bmod p\in R\}|}{|S_i|}-\frac{|R|}{p-1}\right|<\frac3L,
\qquad
\left|\frac{|\{t\in T_j:t\bmod p\in R\}|}{|T_j|}-\frac{|R|}{p-1}\right|<\frac3L.
$$

分母使用各轮实际人数。$E$ 可以依赖初始集合和筛选参数，选定之后与 $i,j,R$ 无关。以 $z=Z$ 为例，例外素数占比严格小于 $1/L$。这是绝对占比误差，对单个很大的 $p$ 无法保证每个余数类都出现。上一版针对缺失类的估计仍有独立作用。

## 四、证明路线

1. **构造统计量。** 在 [BalanceLocal](GoldbachBalanceLocal.lean) 中对每个素数定义三角判别量
   $H_p=\sum_{r=1}^{p-1}(u_r-v)^2/(u_r+v)$。将 $(u_r-v)/(u_r+v)$ 减去其在非零类上的均值，在零类取零。所得函数的绝对值至多为 2，非零类上的均方至多为 $H_p$。若样本无零余数，其样本均值恰为 $H_p$。[中心化](GoldbachBalanceVariance.lean) · [样本恒等式](GoldbachBalanceSignal.lean)
2. **保留筛法节省。** 对每个模数 $m$，在 $p\le Z,\ p\nmid m$ 上求和得到 $g(n)$ 和 $H=\sum H_p$。设 $t=\min(H/4,4\ell)$，$a=t/H$，$H=0$ 时取 $a=0$，$k=2\lfloor4\ell\rfloor$。将筛权平方乘以 $(1+a g(n)/k)^k$。偶次幂保证非负。利用[零类的修正因子](GoldbachBalanceGate.lean)与[完整周期矩估计](GoldbachBalanceEnvelope.lean)，控制乘积的均值和二阶矩。[样本下界](GoldbachBalanceTest.lean)中出现 $e^{t/2}$，周期均值只需付出 $e^{t/4}$。
3. **转入有限区间。** [展开项数和单项周期](GoldbachBalanceLevels.lean)均不超过 $X$。把[有限区间误差](GoldbachBalanceWindow.lean)和[特征测试](GoldbachBalanceTransfer.lean)合并，在单个同余类内得到[指数上界](GoldbachBalanceRow.lean)。沿用[公共例外集](GoldbachDeficitClean.lean) $Q$，其大小至多 $5N/L^4$。对 $T'=T\setminus Q$ 上算出的 $H(T')$，[分组求和](GoldbachBalanceUniform.lean)得到
   $$\sum_T |T|\exp(\min(H(T')/16,\ell))\le (K_C-5)V.$$
   组的权重使用原人数 $|T|$。空组贡献零。
4. **回到原集合。** [BalanceVariation](GoldbachBalanceVariation.lean) 证明 $d_p(T')^2\le2H_p(T')$，且 $d_p(T)\le d_p(T')+|T\cap Q|/|T|$。若 $|T|>L|T\cap Q|$，则 [BalanceRobust.master](GoldbachBalanceRobust.lean) 给出 $J_m(T)\le2H(T')$。其余组总人数至多 $L|Q|\le5F$。对 $H(T')\ge16\log(L/\ell)$ 的组，指数因子至少为 $L/\ell$，从而得到第二节。
5. **跨轮选择。** 由[每轮的人数下界](GoldbachPeelReduction.lean)，两列各轮人数都大于 $(K_C+1)F$。对任意 $\delta>0$，把人数按 $\lfloor\log(|T|/F)/\delta\rfloor$ 分组，每组取人数最少的一轮作为代表。[嵌套性](GoldbachBalanceChain.lean)给出组内总变差至多比代表大 $\delta$。每列至多需要 $3\ell/\delta+1$ 个代表。[两列合并](GoldbachBalancePair.lean)后，例外素数个数乘 $\delta^2$ 至多为 $64(3\ell/\delta+1)\log(L/\ell)$，名单外的占比误差小于 $2\delta+1/L$。取 $\delta=1/L$ 并用[素数计数下界](GoldbachBalanceFrequency.lean)即得第三节。

## 五、还需要证明什么

[BalanceAlternative.alternative](GoldbachBalanceAlternative.lean) 表明，稳定后的较小列若未达到上界，则任意至少含原候选集合一半元素的起始子集，都必须满足上述各轮分布约束。每次选取子集可以有自己的例外名单。

[BalanceRemaining.exact_remaining](GoldbachBalanceRemaining.lean) 在保留此前条件的同时，证明官网命题与加强后的剩余命题等价。还缺少 `BalanceRemaining.Claim` 本身的证明。即使余数分布非常均匀，也仍要利用互补和为 $N$ 的限制与特征测试，或找到其他办法，把规模从 $O_C(V)$ 降到 $O_C(F)$。本版没有向 Goldbach.tech 提交完整题解。

## 六、复核

快速检查在解压目录中运行。

~~~bash
sha256sum -c balance-SHA256SUMS
python3 -B audit_balance.py
~~~

[独立算例](audit_balance.py) 使用有理数核对余数分布与删减误差，使用浮点数抽查指数权重及周期恒等式。[结果](balance-checks.json)包括 22,016 次事件概率检查、26,244 对嵌套集合和 900 次周期恒等式检查。算例不承担渐近定理的证明。

完整复核使用 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已安装依赖的 [Lake 项目根目录](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08448dac710a863aaefa784b2b31b7838b6d70f4/lean) 运行以下命令，替换为实际解压路径。

~~~bash
python3 -B /path/to/Goldbach-Balance/verify_balance.py --kernel
~~~

[验证脚本](verify_balance.py) 从源码编译 227 个模块，检查 [1,386 条定理声明的公理依赖](balance-axioms.txt)并回放全部 31 个新增模块。本版新增 121 条定理声明，含辅助引理。依赖只涉及 `propext`、`Classical.choice` 和 `Quot.sound`。[编译记录](balance-verification.txt) · [内核回放](balance-kernel.txt) · [校验清单](balance-SHA256SUMS)

2026 年 12 月 31 日，官方命令行的实时题目列表将 U4 标为 `open`。用于复现依赖的固定版本题库没有这一条，故通过命令行独立读取实时题面，并与本地 `SemiprimeReduction.Published` 比较。表达式逐字一致，SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`。所有模块均通过了命令行的本地辅助源码检查。官网尚未对这些研究文件作解题验收。
