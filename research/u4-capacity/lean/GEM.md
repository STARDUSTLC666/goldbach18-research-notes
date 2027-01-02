# U4 第四十一版 · 哪些偶数能避开小模数检验

[证明入口](GoldbachGemBounds.lean#L51) · [文献与输入](GEM-SOURCES.md) · [预选清单的条件下界](GEM-LISTS.md) · [复核记录](gem-verification.txt) · [第四十版](ANCHOR.md) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**U4 仍然开放。** 这一版给出了一个逐点判据。如果偶数的素数表示数达到任意固定正比例的 $N/\log^2 N$，每张主特征可行表都会在一个小模数上超标。这个模数小于任意预先给定的正幂 $N^\varepsilon$，误差大于 $N^{1-\varepsilon}$。这里允许根据表选择特征。

再采用 Yafu Wang 的[少表示数定理](https://github.com/wangyafu/goldbach-endpoint-29-225/blob/007273247fef2a136d81eb41de5fb57f10d94e2c/GoldbachT12/B1/SumEndpointModel.lean#L42-L50)，能把避开上述判据的目标数控制在 $X^{29/225}$ 乘一个固定对数幂以内。每个候选子集还可以由更小的子集通过短整数关系生成。本地 Lean 证明了从外部定理到这些结论的推导，未重编外部定理。

## 1. 原题和表示数

设 $N$ 为偶数，$L=\log N$、$\ell=\log L$、$\rho=N/\varphi(N)$，$C\ge0$ 固定。从所有小于 $N$ 的素数中删除 $D$，补入同样多的合数 $A\subset[2,N)$。要求新集合没有和为 $N$ 的两数，包括相同的两个数。记

$$
K=|D|=|A|,\qquad \Delta_\chi=\sum_{x\in A}\chi(x)-\sum_{p\in D}\chi(p),\qquad T=\sqrt N L^C .
$$

主检验要求所有 $q\le\sqrt N$ 的主特征均有 $|\Delta_\chi|\le T$。全检验还包括这些模数的全部非主特征。U4 要对所有全检验可行表证明 $K\ll_C N\ell^2/L^3$。记 $R(N)$ 为有序素数对数。$10=3+7=5+5=7+3$ 计三对，$4=2+2$ 计一对。[两种定义对齐](GoldbachGemTransfer.lean)。

## 2. 对每张表找到超标的非主特征

固定 $b>0$。沿用[第三十九版](BEACON.md)的常数并写

$$
d_C=6\cdot2097152\big(2(C+260)+12\big),\qquad
a=\left\lceil (4d_C+2)\rho/b \right\rceil,\qquad H_N=N/L^{32a+4}.
$$

对充分大的偶数 $N$，若 $R(N)\ge bN/L^2$，则 $H_N>T$。给定任何满足形状要求并通过主检验的表，总存在平方自由整数 $1\le q\le\min(\sqrt N,L^{32a})$，满足 $(N,q)=1$，以及模 $q$ 的一个非主特征，使

$$
\left||D\cap(N\bmod q)|-|A\cap(N\bmod q)|\right|>H_N,
\qquad |\Delta_\chi|>H_N .
$$

这里 $N\bmod q$ 在集合运算中指整个剩余类。若主特征可行表为空，上述全称断言自动成立。它没有给出这种表的存在性。

**关键的一步是允许 $a$ 随 $N$ 变化。** 旧判据对每个固定 $a$ 有各自的渐近起点，逐点代换不能保证有效。这次用 $\rho\le36\ell$ 证明 $a=O_{b,C}(\ell)$。由 $a\ell=o(L)$，可以统一验证筛层上限、取整损失、检验容差与余项。再使用原有的筛不等式得到

$$
\text{检验未能检出}\quad\Longrightarrow\quad
aR(N)\le (4d_C+1)\rho N/L^2.
$$

这与 $a$ 的选择及 $R(N)\ge bN/L^2$ 矛盾。若已知 $R(N)>\rho N/(128 L^2)$，还可[用固定的对数幂](GoldbachGemCut.lean#L34)，无需 $a$ 随 $N$ 变化。

[动态范围](GoldbachGemRange.lean#L37) · [筛层与余项](GoldbachGemLevel.lean#L45) · [逐点必要条件](GoldbachGemDetector.lean#L51) · [任意正幂范围](GoldbachGemBounds.lean#L40)

## 3. 把上游计数用于所有可能的替换

令 $U_C$ 为存在全检验可行表的偶数集，$H_{b,C}$ 为第 2 节结论未成立的偶数集。定义 $S_b$ 为 $R(N)\le bN/L^2$ 的偶数集。对任意固定 $b,C$，在所有充分大的二倍区间 $[X,2X]$ 内，均有

$$
U_C\subseteq H_{b,C}\subseteq S_b.
$$

第一处包含对所有 $N$ 成立。第二处还有严格小于的余量。[Lean 推导](GoldbachGemTransfer.lean#L41)保留了上游对两端点的约定。$S_b$ 只依赖原素数表，和 $C$、具体替换以及 $\varepsilon$ 都无关。

采用[上游输入](GoldbachGemInput.lean) `SumEndpoint(t)`，存在 $b,c,D_0>0$，使对每个固定 $C\ge0$ 和充分大的 $X$，有

$$
|U_C\cap[X,2X]|\le |H_{b,C}\cap[X,2X]|
\le X^t L_X^{D_0},\quad L_X=1+\log(2X).
$$

这里 $t=29/225\approx0.128889$ 是[上游入口](https://github.com/wangyafu/goldbach-endpoint-29-225/blob/007273247fef2a136d81eb41de5fb57f10d94e2c/b1/GoldbachB1/B1_Endpoint29_225.lean#L9-L12)的取值。$b$ 及对数幂都没有在本地数值化。不能把此式用于估算具体有限区间的例外个数。由于 $t>0$，按二倍区间求和也给出同阶的累计上界。最后这一步为纸面推论。

## 4. 候选之间必有怎样的加法关系

令 $S$ 是上述区间内任意一批候选，包括只挑出某类潜在反例的情形。对每个整数

$$
1\le k\le c\,\frac{\log X\cdot\log\log L_X}{(\log L_X)^2},
$$

存在 $B\subseteq S$，满足

$$
|B|^k\le k^k X^t L_X^{D_0+11k}.
$$

若全部目标落在 $[X,5X/4]$，可将 $11k$ 换为 $10k$。每个 $n\in S\setminus B$ 都有表示

$$
qn=\sum_{i=1}^{k}x_i-\sum_{i=1}^{k}y_i,\qquad
q\in\mathbb Z,\quad 1\le |q|\le k,\quad x_i,y_i\in B\cup\{0\}.
$$

例如 $k=2$ 给出 $|B|\le2 X^{29/450}L_X^{D_0/2+11}$，其余项可由至多四个已选数作加减，必要时除以 2。对任意固定 $k$，增长窗口最终都容许它。由此对每个固定 $\delta>0$，选足够大的固定 $k$ 就有 $|B|\le X^\delta$，关系长度随 $\delta$ 改变。这是存在性结论，选出 $B$ 时需要知道候选集。

**证明。** 取按包含关系极大的 $B$，要求其中两个等和 $k$ 元组只能相差重排。固定左元组后，右元组每个位置都从左边至多 $k$ 个值中选。因此等和元组对数 $E_k(B)\le |B|^k k^k$。上游结论对每个非空子集都保证 $E_k(B)\ge |B|^{2k} X^{-t} L_X^{-D_0-11k}$，合并即得基数界。

把遗漏的 $n$ 加入 $B$，必出现两组等和而重数不同的元组。若两边 $n$ 出现次数相同，可把所有 $n$ 同时换成 $B$ 中一个固定元素，仍留下非平凡关系，与选择矛盾。两边 $n$ 的次数差就是所需的非零系数。空集单独处理。

[能量上界](GoldbachGemFree.lean#L37) · [非零系数](GoldbachGemSpan.lean#L44) · [生成子集](GoldbachGemBasis.lean#L48) · [带增长窗口的推导](GoldbachGemResult.lean#L48)

## 5. 还缺什么

上游估计和上述生成关系都允许孤立例外。即使每个大区间只有一个候选，仍需控制它上面的全部替换。第四十版的必补集只强制主特征最优表，无法直接约束较短的全特征可行表。[预选清单推导](GEM-LISTS.md)又说明，在一个明确的素数特征和假设下，稀少表示时任何足够短的预选清单都可能被大替换同时通过。仍需弄清对整组特征的同时约束如何压低容量，或能否在无穷多个偶数上构造反例。
