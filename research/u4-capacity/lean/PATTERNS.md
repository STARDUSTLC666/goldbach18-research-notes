# U4 第十五版 · 同时计算余数与补数的小素因子

[Goldbach.tech 现行题目](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [第十四版的约数上界](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/81ca8881cf1ea1932b82d12896cb0c69903d98a3/research/u4-capacity/lean/MOMENTS.md) · [最终等价命题](GoldbachPatternRemaining.lean) · [验证脚本](verify_patterns.py)

**现行 U4 仍开放。** 这次证明可以排除一类有规律的删除。例如，知道哪些小素数整除补数后，如果能把原数模 $q$ 的余数缩小到很短的候选名单，那么猜中的元素总数已经符合 U4 所求上界。即使每个小素数的单独出现频率都很普通，这个判据也能利用它们之间的关联。

最重要的限制是还没有证明每个足够大的剩余集合都必须出现这种规律。下面给出新的计数界、它能处理的情况和仍需证明的命题。

## 1. 原问题与比较模型

固定 $C\ge0$，令 $N$ 为充分大的偶数。从小于 $N$ 的素数中删除集合 $D$，加入集合 $A\subseteq[2,N)$ 中的合数。要求 $|D|=|A|$，替换后没有两个数的和为 $N$，包括两次使用同一个数。对每个正整数 $q\le \sqrt N$ 和每个模 $q$ 的狄利克雷特征 $\chi$，要求

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le \sqrt N(\log N)^C .
$$

下文把满足以上条件的替换称为合格替换。记 $S=D\cup A$，采用自然对数，并置

$$
L=\log N,\quad \ell=\log L,\quad
V=\frac{N\ell}{L^2},\quad F=\frac{N\ell^2}{L^3},\quad E_0=\frac{N}{L^5}.
$$

U4 要求对所有合格替换证明 $|D|\ll_C F$。本版研究的是任意 $U\subseteq S$。选定

$$
1\le q\le X=\lfloor\exp(L/16)\rfloor,\qquad
W\subseteq\{p\ \text{为素数}\mid p\le y,\ p\nmid Nq\},\qquad
y=\left\lfloor\exp\left(\frac{L}{576\ell}\right)\right\rfloor .
$$

给原数 $n$ 记下两个量，得到标签 $v(n)=(n\bmod q,H(n))$，其中 $H(n)=\{p\in W\mid p\mid N-n\}$。标签记录了哪些素数出现，也记录了哪些没有出现。令 $\Omega$ 为所有既约余数与 $W$ 的所有子集组成的直积。在 $\Omega$ 上定义

$$
\pi_W(H)=\prod_{p\in H}\frac1{p-1}
          \prod_{p\in W\setminus H}\left(1-\frac1{p-1}\right),
\qquad
\mu_{q,W}(r,H)=\frac{\pi_W(H)}{\varphi(q)} .
$$

在既约余数中，$N\bmod p$ 占 $p-1$ 个选择之一。按中国剩余定理，在模 $q\prod_{p\in W}p$ 的既约余数中均匀抽取就会得到上述分布。$N$ 为偶数保证 $2\notin W$，所以每个标签的参考概率都为正。[PatternLaw.total](GoldbachPatternLaw.lean) 验证概率之和为一。**没有假定真实删除或新增满足这个独立分布。** 允许在看到替换后选择模数、素数表和待统计的标签。

## 2. 三种可直接使用的上界

### 任意一组标签

记 $c_C=6\cdot2097152\cdot(2(C+1)+12)+1$，$B=128c_C V$。对任意 $J\subseteq\Omega$，[PatternEvent.count](GoldbachPatternEvent.lean) 给出

$$
\#\{n\in S\mid v(n)\in J\}\le B\mu_{q,W}(J)+534E_0. \tag{1}
$$

如果 $L\mu_{q,W}(J)\le K\ell$，则右侧至多 $(128c_C K+534)F$。大量标签取并集时仍只加一次 $534E_0$。更强的 [PatternEvent.cover](GoldbachPatternEvent.lean) 允许把余数与 $q$ 不互素的全部元素也计入左侧。

例如根据 $H$ 列出候选余数集合 $f(H)$，对 $S$ 中所有原数预测其模 $q$ 的余数。设

$$
a=\sum_{H\subseteq W}\pi_W(H)
\#\{r\in f(H)\mid 0\le r<q,\ \gcd(q,r)=1\}.
$$

[PatternPredict.predict](GoldbachPatternPredict.lean) 给出猜中总数至多 $B\,a/\varphi(q)+534E_0$。这里的平均名单长度按参考概率计算。若每张名单长度不超过 $k$ 且 $kL\le\ell\varphi(q)$，那么猜中总数至多 $(128c_C+534)F$。取 $k=1$ 就是根据因子组合猜一个余数。

### 允许不同模数分别覆盖不同元素

设有任意有限组检验，每项选自己的 $q_i,W_i$ 和函数 $0\le f_i\le b_i$。它可对非既约余数赋值，参考均值 $m_i$ 只在 $\Omega_i$ 上计算。若

$$
L\sum_i m_i\le\ell,\qquad \sum_i b_i\le L^2\ell^2,\qquad
\sum_i f_i(v_i(n))\ge1\quad(n\in U),
$$

则 [PatternMix.sharp](GoldbachPatternMix.lean) 证明 $|U|\le(128c_C+534)F$。各个检验可以只贡献一部分权重。若每项是一个事件的指示函数，这是允许不同元素由不同模数覆盖的并集估计。证明对各项先求和，再用 $E_0L^2\ell^2=F$。

### 整个联合分布的偏离程度

只看哪些标签出现会漏掉另一类关联。有的标签全部出现，频率却很不均匀。为统计整个非空集合 $U$，把非既约余数统一映到 $1\bmod q$，保留 $H(n)$，记作 $\tilde v(n)$。上一节的原始标签计数和多模数检验不需要这一步。设 $\nu_U$ 是 $\tilde v$ 在 $U$ 上的经验分布，定义相对熵

$$
I_{q,W}(U)=\sum_{\nu_U(v)>0}\nu_U(v)\log\frac{\nu_U(v)}{\mu_{q,W}(v)} .
$$

对于 $|U|\ge F$，[PatternKL.bound](GoldbachPatternKL.lean) 给出

$$
|U|\exp I_{q,W}(U)\le 128\,e\,c_C V . \tag{2}
$$

因此只要 $I_{q,W}(U)\ge\ell-\log\ell$，就有 $|U|\ll_C F$，因为 $\exp(\ell-\log\ell)=L/\ell$。小于 $F$ 的集合自动满足所需上界。这个结论使用整个 $U$，包括先前计入误差的元素。

[PatternKL.optimal](GoldbachPatternKL.lean) 还证明了这一指标的含义。在所有参考均值至多为一、在已观察标签上为正的非负函数 $w$ 中，经验平均 $\frac1{|U|}\sum_{n\in U}\log w(\tilde v(n))$ 的最大值恰好是 $I_{q,W}(U)$。取 $w=\nu_U/\mu_{q,W}$ 即可达到。

## 3. 证明要点

**让同余类和补数分别取值。** 要计数 $n\bmod q=r$ 且 $H(n)=H$ 的原数，令 $m=q\prod_{p\in H}p$。若该类非空，选其中一个数 $a$，用 $T=a+Nm$ 代表这组同余条件。该类中每个 $n$ 都满足 $m\mid T-n$，并且对 $p\in W\setminus H$ 有 $p\nmid N-n$。在 [OffsetRows.row](GoldbachOffsetRows.lean) 中，同余类代表可以换成任意 $T\ge N$，计数仍截断在 $N$。对每个固定素因子 $p$，另一因子的求和长度仍由 $N/(pm)+1$ 控制。

[OffsetEnergy.weighted_all](GoldbachOffsetEnergy.lean) 和 [OffsetSieve.progression](GoldbachOffsetSieve.lean) 在 $m\le X^2$ 下给出半素数的筛法上界。这里取两素因子都在 $\sqrt N/L^{C+5}$ 与 $\sqrt N L^{C+5}$ 之间的新增数。对整除 $m$ 的素数，平移后共留下 $\varphi(m)$ 个可用位置。对不整除 $m$ 的素数，保留原同余条件，并排除 $W\setminus H$ 指定的补数余数。

**把筛法因子写成参考概率。** 由于 $\gcd(q,\prod_{p\in H}p)=1$，$1/\varphi(m)$ 正好给出既约余数和命中素数的因子。排除每个未命中的素数会产生修正因子 $(p-1)^2/((p-1)^2-1)$。所有修正因子的乘积至多为二，来自

$$
\prod_{j=2}^{t}\frac{j^2}{j^2-1}=\frac{2t}{t+1}\le2 .
$$

由 [PatternCost.estimate](GoldbachPatternCost.lean) 和 [PatternAtoms.bound](GoldbachPatternAtoms.lean)，对补数中由不超过 $y$ 的素数构成的最大因子不超过 $X$ 的上述半素数，每个标签的数量至多为 $64c_C V\mu_{q,W}(v)$。这个截断保证 $m\le X^2$。

**一次选定例外集。** 固定 $q$。沿用 [ProfileMatching.matching](GoldbachProfile.lean)，除了至多 $268E_0$ 个删除，每个删除都能与新增侧上述范围内的一个半素数配对，且不同删除的配对对象互不相同。配对元素的余数和补数中由小素数构成的最大因子都相同。再扣除新增侧至多 $2E_0$ 个偏离半素数范围的元素，以及两侧各至多 $132E_0$ 个小素数部分过大的元素。

[PatternTransfer.uniform](GoldbachPatternTransfer.lean) 因此给出 $R_q\subseteq S$，满足 $|S\setminus R_q|\le534E_0$。对同一个 $R_q$，所有允许的 $W$ 和全部标签都满足

$$
\#\{n\in R_q\mid v(n)=v\}\le B\mu_{q,W}(v) .
$$

$R_q$ 中所有余数都与 $q$ 互素。把所需标签求和，再加回例外集，就得到式 (1)。不同的 $q$ 可以有不同的例外集。

**把例外纳入相对熵。** 对原数 $n<N$，命中素数的乘积整除正整数 $N-n$。结合未命中因子的估计，[PatternScore.floor_mass](GoldbachPatternScore.lean) 给出 $\mu_{q,W}(\tilde v(n))\ge1/(64N^3)$。因此参考均值至多为一的非负函数在真实标签上的值至多为 $64N^3$。

给定非空 $U\subseteq S$，设 $b=B/|U|$。对 $U\cap R_q$ 中的元素，应用 $\log(w/b)+1\le w/b$，再用 $R_q$ 的标签计数界求和，得到的和至多为 $|U|$。对 $U\setminus R_q$ 中每个元素，$\log(w/b)+1\le6L$。[PatternEntropy.variational](GoldbachPatternEntropy.lean) 得到

$$
\sum_{n\in U}\log w(\tilde v(n))
\le |U|\log(B/|U|)+3204E_0L .
$$

当 $N$ 充分大时，$3204E_0L\le F$。取最优函数并用 $F\le |U|$，即得式 (2)。

## 4. 剩余问题

补数 $N-d$ 既非素数也不在 $A$ 中的删除 $d$ 可以放回而不产生和为 $N$ 的数对。把它们记作 $D_0$。[上一版的等价归约](GoldbachTauReduction.lean) 已证明，只需控制 $D_0$ 中满足

$$
\tau(N-d)<\frac{L^{e\log 2}}{\ell^{\log 2}}
$$

的元素总数，其中 $\tau$ 是正约数个数。若继续使用旧的素数表、区间和同余类限制，得到 [TauReduction.residual](GoldbachTauReduction.lean) 定义的集合 $R$。本版证明还可以同时加上以下要求，对每个 $U\subseteq R$ 且 $2|U|\ge|R|$ 的子集成立。

1. [上一版单个素因子的最优得分](GoldbachRemaining.lean) 低于 $\ell-\log\ell$。
2. 对所有允许的 $q,W$，相对熵 $I_{q,W}(U)<\ell-\log\ell$。
3. 不存在第 2 节所述的多模数加权覆盖。

任一要求失败时，已有上界给出 $|R|\le2|U|\ll F$，常数可以依赖固定参数。所有检验仍对原替换施加。[PatternRemaining.exact_remaining](GoldbachPatternRemaining.lean) 保留原归约的所有量词，对每个固定的权重上限 $H\ge0$ 和整数 $k\ge1$，证明现行 U4 与在以上限制下控制 $|R|$ 的命题双向等价。

**缺口**　如果联合分布接近参考模型，相对熵可能很小。式 (2) 在这种情况下只给出 $O_C(V)$，与目标相差因子 $V/F=L/\ell$。这个比值只比较两条估计。尚无证明说明低约数的可恢复删除必有足够大的偏离，或必有代价满足要求的覆盖。这里没有证明 U4 或强哥德巴赫猜想。

## 5. 有限算例与复核

[有限检查脚本](audit_patterns.py) 使用分数做精确计数，涉及对数时使用 50 位十进制精度。它检查了 15,825 组同余类平移、650 组中国剩余定理分布以及 3,250 个候选名单规则。另对 $N=128$ 的合格替换 $D=\{5,19,23,31,61\}$、$A=\{9,33,35,51,63\}$，遍历 $S$ 的 1,023 个非空子集、4 个模数，核对相对熵和 12,276 个函数得分。这个小例子用三角不等式满足 $C=0$ 的特征检验。有限检查只验证代数关系，未在小 $N$ 上假定渐近定理的范围。

**为什么要看联合分布。** 取 $q=97$、$W=\{3,5,7\}$。共有 96 个既约余数和 8 种因子组合。脚本依据中国剩余定理生成三组整数样本。每组的余数分别均匀，因子组合的频率分别等于 $\pi_W$。

| 样本 | 联合分布的相对熵 |
| --- | ---: |
| 严格按参考概率配对 | 0 |
| 将每个余数固定分配给一种因子组合 | 1.70604353 |
| 上述两组等量混合，所有 768 个标签均出现 | 0.43791273 |

第二组由余数预测因子组合的成功率为一。同一规则在参考分布下只有 $65/288$ 的成功率。三组都是用来检验指标的整数样本，没有要求它们构成合格替换或达到渐近阈值。

**独立复核。** 本版只依赖 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复核链含 32 个已有模块和 14 个新模块，共 728 条定理声明，其中本版新增 61 条，包含辅助引理。源码中的原题位于 [SemiprimeReduction.Published](GoldbachCertificates.lean)。2026 年 12 月 31 日通过官方命令行核对的题面 SHA-256 为 `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a`，任务状态为开放。

在本目录运行以下两条命令即可核对文件并重做有限检查。需要 Python 3.11 或更新版本。

~~~bash
sha256sum -c patterns-SHA256SUMS
python3 -B audit_patterns.py
~~~

在已安装指定 Mathlib 版本的 Lean 项目根目录运行下列命令。可使用[原项目的固定工具链](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08448dac710a863aaefa784b2b31b7838b6d70f4/lean)。请使用实际解压路径。

~~~bash
python3 -B /path/to/Goldbach-Patterns/verify_patterns.py --kernel
~~~

脚本检查 Lake 清单和原题摘要，在新临时目录按依赖顺序编译源码并逐条检查公理。若已配置 Lean 和 `LEAN_PATH`，可加 `--use-lean-path`。选项 `--kernel` 会对所有新模块额外运行 leanchecker。本次内核回放与整包重编译分开执行。公理输出只含 `propext`、`Classical.choice` 和 `Quot.sound`。上述研究不需要广义黎曼猜想。

[重编译输出](patterns-verification.txt) · [公理清单](patterns-axioms.txt) · [内核回放](patterns-kernel.txt) · [有限检查](patterns-checks.json) · [文件摘要](patterns-SHA256SUMS)

这些是本地研究验证记录。官网命令行仅按辅助模块做了本地源码检查，未向平台提交整题，也未在本包收录平台私密题解。
