# 首次筛空前的活跃层与幂次改进

本组八个模块的主结论在 `Gold32`。深度 $u$ 首次筛空指 `Frontier.Last n u`，即 $u-1$ 层仍有无序分拆而 $u$ 层已无分拆。下文 $\ell(x)=\lfloor\log_2 x\rfloor$，所有除法取整的位置显式标出。

## 对所有偶数的上界

`upper_spread ev l` 取 $q=780000$。若 $3\mid n$，`upper_spread_three ev l h3` 可以取 $q=390000$。两条定理均无输入大小门槛，结论是

$$
n^{8(q+1)}<2^{4039}(2^{4039}u^{39})^q.
$$

等价的实数指数为 $39q/(8(q+1))$，依次约为 $4.874993750008$ 和 $4.874987500032$，前置系数为 $2^{4039/8}$。R31 的指数是 $39/8$，系数较小，为 $2^{4000/8}$。新式在 $u>2^{q+1}$ 时更强，两个结论均保留。`live_spread` 与 `live_spread_three` 给出相反不等式成立时的直接存活定理，假定 $u\ge2$，证明使用最先筛空的深度。

## 初筛分拆与活跃层

对 $n\ge 2^{20000}$ 的偶数，令 $b=\ell(n)$，取 R31 的第 39 次整数根 $d$，精确满足

$$
2^{4000}\le d,\qquad 2^{4000}d^{39}\le n^8<2^{4000}(d+1)^{39},\qquad n<(d+1)^5.
$$

记 $W=W(d,n)=\prod_{5\le p\le d,\ p\mid n}(p-1)/(p-2)$，仅对素数相乘。`weighted_source` 证明存在无序分拆的小加数集 $S$，满足 `Gold32.Source n d S` 且 $Wn\le78|S|b^2$。每对的两项都不被 $d$ 以内的任何素数整除。R31 的比例下界给出 $n\le39Tb^2$，其中 $T$ 为长度 $\lfloor(n-3)/6\rfloor$ 的下界筛计数。加权窗口先给出至少 $WT$ 个有序首项，映到小加数至多合并两项。$3\mid n$ 时用两个模 6 类，`weighted_source_at` 的左端可乘 2。

设 $A=\mathrm{active}(n,d,u)$ 由 $d<p\le u$ 且确有分拆在 $p$ 首次消失的层组成。若在 $u$ 首次筛空，`active_exact` 给出这些层命中全部 $S$。对 $E$ 中每个素数满足 $d<p$ 且 $p^2\le n$ 的集合，原有 `union_cost` 给出

$$
|\mathrm{struck}(n,S,E)|b^2\le5000 W n\,\mathrm{mass}(E),
\qquad \mathrm{mass}(E)=\sum_{p\in E}1/p.
$$

取 $E=A$，两边的 $Wn>0$ 可约去。`active_spread` 给出 $1\le C\,\mathrm{mass}(A)$ 且 $d+1\le C|A|$，其中 $C=390000$。$3\mid n$ 时 `active_spread_three` 将 $C$ 降为 $195000$。

## 二倍区间与指数

`short_interval` 允许任意整数起点 $N\ge2^j$。对 $(N,2N]$ 内任意素数集合 $P$，其积整除 $\binom{2N}{N}\le2^{2N}$，故 $j|P|\le2N$。再由 $p\ge N+1$ 得 $j\,\mathrm{mass}(P)<2$。当 $N=2^i$ 且 $j=i$ 时即有 $i|P|\le2\cdot2^i$。

取 $j=\ell(d)$。把 $(d,d2^L]$ 按倍增分段可知，正长度时其活跃层的倒数和严格小于 $2L/j$。`active_gain` 因此给出

$$
d2^{\lfloor j/(2C)\rfloor}<u,\quad d^{2C+1}<(2u)^{2C},\quad
\max(0,j-2CL)d2^L\le Cj\,|\{p\in A:p>d2^L\}|.
$$

最后一式对每个自然数 $L$ 成立。令 $q=2C$。由 $2(q+1)\le d$ 得 $(d+1)^{q+1}\le2d^{q+1}$，这一取整代价只付一次。代入整数根夹逼得上述幂次界。较小输入用 R31 的 `New18.upper39` 和 $n^8<2^{160000}$ 合并。Lean 语句保留乘积形式，避免展开数十亿位常数。

## 可避开的素数和进一步筛深

`weighted_avoid` 的 $d,S$ 在选取 $E$ 之前固定。若 $E$ 满足 `Deep n d E` 且 $780000\,\mathrm{mass}(E)\le1$，删去所有被 $E$ 命中的分拆后，余集 $T$ 仍有 $2|T|\ge|S|$，且 $Wn\le156|T|b^2$。充分条件之一是 $780000|E|\le d+1$。

`abundant_spread` 进一步取 $U=d2^{\lfloor\ell(d)/1560000\rfloor}$。因 $U^2\le d^4\le n$，可同时避开 $(d,U]$ 内全部素数。保留的 $T$ 满足同一 $156$ 下界，每个加数的全部素因子大于 $U$，按重数计每侧至多四个素因子。这里尚未得到双素数，也没有排除所有首次筛空的可能。

完整编译顺序见本目录源码压缩包中的 `order.txt`。
