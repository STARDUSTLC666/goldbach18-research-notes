# U4 第三十七版 · 从余数配对到非零偏移上的实际表示数

[固定样本的最大值 11,009](MAXIMUM.md) · [官网原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh) · [上一版](PRISM.md) · [等价定理](GoldbachEchoFinal.lean#L27) · [复核脚本](verify_echo.py)

**一般 U4 仍开放。** 本版一方面精确确定了 $N=176400,C=0$ 的有限极值，另一方面对一般的充分大偶数证明了新的必要条件。若删除集足够大，虽然替换后的集合不允许凑出 $N$，却必须在一批可明确描述的 $N\pm kp$ 上产生很多实际表示。对这批数的表示总数给出所需上界，就能完成上一版余下的低偏差情形。

## 1. 计数时保留哪两个集合

设 $P$ 是小于 $N$ 的素数集，$D\subseteq P$ 是删除集，补入集 $A$ 由 $[2,N)$ 中的合数组成。记

$$
K=|D|=|A|,\qquad H=|P|,\qquad S=(P\setminus D)\cup A.
$$

要求 $S$ 中没有和为 $N$ 的两个元素，允许同一元素使用两次。固定 $C\ge0$。每个 $1\le q\le\sqrt N$ 以及每个模 $q$ 狄利克雷特征都应满足

$$
\left|\sum_{x\in A}\chi(x)-\sum_{x\in D}\chi(x)\right|\le T=\sqrt N\,(\log N)^C.
$$

令 $L=\log N$、$\ell=\log L$、$F=N\ell^2/L^3$。U4 的目标为 $K\ll_C F$。已有一般上界仍为 $O_C(N\ell/L^2)$，两者相差 $L/\ell$。

本版把补入元素放在第一位，第二位允许整个替换后的集合。令

$$
r(y)=\#\{(x,z)\in A\times S:x+z=y\},\quad
R_t(U,V;a)=\#\{(x,z)\in U\times V:x+z\equiv a\pmod t\}.
$$

所有数对均有序。$r(N)=0$。因此 $R_t(A,S;N)$ 中每一项都来自真正的非零偏移。这一点在转为整数和时很重要。第一位只取 $A$，所以 $r(y)$ 不包括两个保留素数给出的表示。

## 2. 可以在看到替换之前预选一份清单

[EchoModel.preselect](GoldbachEchoModel.lean#L24) 和 [EchoModel.all_swaps](GoldbachEchoModel.lean#L45) 给出如下结论。对充分大的 $N$，可以只根据 $P$ 和 $N$ 选出一组正整数 $J\subseteq[1,\sqrt N]$，满足

$$
|J|\le 16 L^6/\ell^2,\qquad M=\prod_{q\in J}q.
$$

这张清单对所有通过检验且 $K\ge F$ 的替换通用。每个 $1\le t\le\sqrt N$，包括素数幂及一般合数，每个 $a\in\mathbb N$，令 $g=\gcd(t,M)$。则

$$
\left|t R_t(A,S;a)-g R_g(D,P;a)\right|\le 2KH/L.
$$

当 $g=1$ 时，右侧比较对象为 $KH$。当 $g=t$ 时，结论只把两列换回原集合上的计数，模数没有缩小。第三十六版的例外素数名单依赖于具体替换，控制的是单个集合在可逆余数类上的占比。本版改为控制两个集合的和，并在 $\sqrt N$ 范围内允许任意正整数模数。

### 证明的关键

给每个集合 $U$ 定义 $E_d(U)$ 为所有既约加法频率 $h/d$ 上未归一化指数和的模平方之和，频率按模 $d$ 的单位计。对 $U\subseteq[0,N)$，沿用[上一版接入的有限加法大筛](GoldbachPrismRows.lean)，

$$
\sum_{1\le d\le Q} E_d(U)\le (N+Q^2)|U|.
$$

[约分后的频率](GoldbachEchoFractions.lean)把模 $t$ 的完整傅里叶和按 $d\mid t$ 精确分组，使用 $\sum_{d\mid t}\varphi(d)=t$ 验证没有缺项。位移 $a$ 在每项中只引入一个模长为 1 的因子。[两次柯西不等式](GoldbachEchoPairs.lean#L100)给出

$$
\left(tR_t(X,Y;a)-gR_g(X,Y;a)\right)^2
\le
\left(\sum_{\substack{d\mid t\\d\nmid M}} E_d(X)\right)
\left(\sum_{\substack{d\mid t\\d\nmid M}} E_d(Y)\right).
$$

[选取清单](GoldbachEchoSelect.lean#L40)时只看 $Y=P$。每当某个 $t$ 的未覆盖因子之和过大，就把 $t$ 加进清单，使这些因子从此全部被覆盖。Lean 证明通过取满足累计下界的最大基数子族实现这一步。每个因子的贡献至多花费一次。[通用不等式](GoldbachEchoUniform.lean#L39)给出，对所有大小至少 $F$ 的 $X$，同一张清单使上述差的绝对值至多 $\delta |X|H$，且

$$
|J|\delta^2 F H\le(N+Q^2)^2.
$$

取 $Q=\lfloor\sqrt N\rfloor$、$\delta=1/L$，再用 $H\ge N/(4L)$。换回原题集合时，对一个变量固定另一个集合，把每行写成模 $t$ 的周期函数。各行乘 $t$ 后最多 $2N$。由[原题检验的转移界](GoldbachEchoTransfer.lean)，两次换列合计费用至多 $16N\sqrt{\sqrt N}\,T$。[对固定的检验指数](GoldbachEchoCost.lean)，这个误差最终至多 $F H/L$。

## 3. 大于平方根的素数揭示实际偏移

取

$$
W=N\ell/L^3,\qquad \mathcal P=\{p\text{ 素数}:W/16<p\le W\}.
$$

以下只讨论充分大的 $N$，此时 $\sqrt N\le W/16$，且 $W/(4L)\le|\mathcal P|\le4W/L$。大素数这里用于观察配对，本版没有要求原题在这些大模数上额外通过特征检验。

对每个 $p$ 可以单独选剩余类 $a_p$。若有 $b\ge0$ 满足

$$
\sum_{p\in\mathcal P}\left|pR_p(A,S;a_p)-KH\right|
\ge b\,|\mathcal P|KH,
$$

则 [EchoCritical.discrepancy](GoldbachEchoCritical.lean#L58) 给出

$$
\boxed{b^2 K\le256 F}.
$$

原因是每个素数只有一个大于 1 的因子。把第二节的分解用于素数，并在所有素数上再用一次柯西不等式，得到左侧平方至多 $(N+\lfloor W\rfloor^2)^2 K H$。除以 $(|\mathcal P|KH)^2$ 并代入上面的界即可。这里甚至只需要集合的大小与范围，尚未用到全部特征检验。

称 $p\in\mathcal P$ 合格，当且仅当对所有 $a$ 都有 $|pR_p(A,S;a)-KH|<KH/2$。若 $K>4096 F$，[超过一半](GoldbachEchoCritical.lean#L66)的素数合格，否则在每个不合格的素数上选取一个失败余数，就可取 $b=1/4$。

### 只留下表示数足够多的非中心整数和

对每个合格 $p$，定义

$$
Y_p=\{0\le y<2N:y\ne N,\ y\equiv N\pmod p,\ r(y)\ge KH/(12N)\},\qquad
Y=\bigcup_{p\text{ 合格}}Y_p,\qquad U=\sum_{y\in Y}r(y).
$$

由于 $r(N)=0$，去掉中心不会损失任何表示。模 $p$ 的这条等差数列至多有 $3N/p$ 项。抛掉低于阈值的项，乘 $p$ 后总损失至多 $KH/4$。因此

$$
KH/4\le p\sum_{y\in Y_p}r(y)\le 3KH/2.
$$

不同合格素数给出的 $Y_p$ 两两不交。否则 $0<|y-N|\le N$ 被两个不同且大于 $\sqrt N$ 的素数同时整除。这里使用了非零偏移，并且只在去掉中心后计数。

[汇总界](GoldbachEchoTally.lean#L61)和[反向估计](GoldbachEchoTally.lean#L92)为

$$
K>4096F\ \Longrightarrow\ KH\le32L U,\qquad
L U\le96K H.
$$

第二个不等式无需删除数下限。对 $K>4096F$，[不同整数和的数量](GoldbachEchoSpread.lean#L72)与[逐项条件](GoldbachEchoSpread.lean#L47)还满足

$$
|Y|\ge\frac{N}{128L^2},\qquad
y=N\pm kp,\quad 1\le k\le16 L^3/\ell,\quad r(y)\ge K/(48L).
$$

这里的 $k$ 是乘在大素数上的小整数，偏移 $kp$ 本身可以很大。

## 4. 偶数限制、逐项上界与剩余命题

重新使用全部特征检验。把补入集合中最小素因子落在 $(\sqrt N/L^{C+3},\sqrt N]$ 以外的元素，以及所有不超过 $\lfloor N^{1/16}\rfloor^4$ 的元素列为例外。由上版截断界，两者合计至多 $13N/L^4$ 个。固定一个和 $y$，例外落在两个位置的表示合计至多 $26N/L^4$ 个。

若 $K>4096F$，每个 $y\in Y$ 的表示数都超过这个损失。因此至少有一对表示的两端都没有小素因子，特别是两端均为奇数。所以 **$Y$ 全部由正偶数组成**。把剩余的第一个数代入已有[双余数筛](GoldbachFreeSieve.lean)，在每个小素数 $p$ 处避开 $0$ 与 $y\bmod p$。由[逐项界](GoldbachEchoSieve.lean#L93)，

$$
r(y)\le c_C F,\qquad c_C=48\cdot 6\cdot2097152\big(2(C+264)+12\big)+37 .
$$

据此 [EchoFinal.extensive](GoldbachEchoFinal.lean#L50) 给出 $KN\le128 c_C F L^2|Y|$。所以若能证明 $L^2|Y|\le B N$，就有 $K\le\max(4096,128c_CB)F$。这是充分条件，尚未得到所需的 $B$。

[EchoFinal.equivalent](GoldbachEchoFinal.lean#L27) 还给出一条等价归约。记 $M_{36}$ 为[上一版](PRISM.md)中删除集和补入集的乘法特征联合平方和。一般 U4 等价于在 $M_{36}\ell<K^2L$ 的合格替换上证明

$$
\boxed{L\sum_{y\in Y}r(y)\ll_C FH}.
$$

等价性由上面的双向估计和上版对高平方和情形的证明得到。**未解决的一步正是这个总量上界。** 已有逐项上界乘以全部可能偏移的个数，仍会损失对数因子。若能控制不同合格素数上高表示次数出现的频率，才有希望补上这一差距。本版没有假设不同素数上的事件独立，也没有使用 GRH。

## 5. 如何复核

- [固定极值与整数表](MAXIMUM.md)包含无需 Lean 的完整检查方法。[独立检查器](check_echo.py)只需 Python 3.11 以上版本。
- [Lean 验证脚本](verify_echo.py)沿用[第三十六版的 35 份上游源码](OPENAI-REVIEW.md)。原始依赖为 [openai/math 固定提交的第 013 组](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/013.md) 内的有限结果。传入 `--openai-lean` 指定该提交的 `lean` 目录。离线包已按默认路径放置原始文件。
- 已有 Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 时，在相应项目根目录执行以下命令，将 `$src` 换为本次检出或解压的 `lean` 目录。不要使用 Python 的 `-O` 选项。

```powershell
$src = 'E:\U4\lean'
py -3.13 -B "$src\check_echo.py"
py -3.13 -B "$src\audit_echo.py"
py -3.13 -B "$src\verify_echo.py" --static
py -3.13 -B "$src\verify_echo.py" --kernel
```

本次核对了旧版 32 个本地构建模块的输入并复用它们。新增的 19 个模块逐个编译和重放。默认验证脚本从源文件重新构建全部 51 个模块。`--kernel` 同时重放本版和第三十六版新增的模块。`--separate` 取消第三十五版及以前 322 份源码的分组。本次未逐个重新编译这些旧文件。

[验证说明](echo-verification.txt) · [新增模块重放](echo-kernel.txt) · [公理报告](echo-axioms.txt) · [计算摘要](echo-checks.json) · [校验清单](echo-SHA256SUMS)
