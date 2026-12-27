# 平方附近的末层容量

对偶数 $n$，设 `Frontier.Last n d`，即深度 $d-1$ 仍有分拆，深度 $d$ 首次筛空。记 $C$ 为 `Gold29.stock n (d-1)` 的基数，每组无序分拆只计一次。以下除法向下取整，减法在零处截断，$\ell(x)=\lfloor\log_2 x\rfloor$，并约定 $\ell(0)=0$。

$$
m=\left\lfloor\frac{\lfloor n/d\rfloor+5-d}{6}\right\rfloor,
\quad k=\ell(m),\quad
\lambda=\begin{cases}2&3\mid n,\\1&3\nmid n.\end{cases}
$$

- `Gold32.last_plain` 给出 $C\le1+\lambda m$，包括 $m=0$。
- `Gold32.near_all` 在 $n\le2d^2$ 时取 $t=\ell(\ell(d)+2)+3$，证明下面两条不等式。端点的平方对角项也包含在计数中。
- `Gold32.last_all` 对所有这样的首次筛空给出相同两条不等式，取 $t=\ell(\ell(n)+1)+3$。

$$
(C-1)k^2\le5100\lambda t m,\qquad
(C-1)\max(0,k-82)^2\le3156\lambda t m .
$$

原有 R18 的 `Frontier.Square.strict` 已在 $n<2d^2$ 时证明较小项是素数，较大项是 $d$ 乘以 $[d,2d)$ 内的素数。本次将 R29 用于整段 $n/d$ 的筛法局部化至宽度约为 $(n-d^2)/(6d)$ 的等差数列。证明也适用于没有筛空的单个损失层，见 `Gold32.layer_rows`、`layer_weight`、`layer_all`。上述结论只给容量上界，无从单独排除首次筛空。

## 证明

1. 若某一侧在第 $d$ 层消失，它形如 $a=dx$ 且 $x\ge d$。补数 $b<d$ 时只能是 $n\bmod d$，至多一组。其余分拆有 $b\ge d$，两侧均避开 2、3，故 $x=d+2u+6i$，其中 $0\le u<3$，$0\le i<m$。因 $a\bmod3$ 同时避开 0 和 $n\bmod3$，可用的 $u$ 恰有 $\lambda$ 个。
2. 对每条数列 $a=d(d+2u)+6di$，素数 $5\le p\le z<d$ 给出禁类 0 和 $n\bmod p$。两类重合时，按当时尚存的指标，补删最少命中的非零类。用中国剩余定理和 `Actual.counts` 得每行至多 $W(z,n)\,\mathrm{tally}(z,m)$，其中 $W$ 是 R28 的 `pruneWeight`。取 $z=0$ 即得朴素界。
3. $k\ge386$ 时令 $j=\lfloor10(k-74)/51\rfloor$，$z=2^j$。由 $m<d^5$、$5j\le k$ 得 $z<d$。直接在长度 $m$ 上使用 R28 的密度上界和比例判据，得 `Gold32.any_tally` 的 $\mathrm{tally}(z,m)(k-82)^2\le526m$，无需把长度上调到二次幂。R30 的一次对数修正和 R29 的立方界合给 $W\le6t$。
4. $128\le k<386$ 时用固定 $z=83$。内核核验 $A(83)\le253$ 及 $W(83,0)\rho(83)\le369/1000$，R18 误差界给 $8(C-1)\le3\lambda m$。这条 `Gold32.medium` 也适用于更大的 $k$。$k<128$ 时用朴素界。两个对数界在小宽度可能较松，适用时可同时取这些上界中的最小值。

按 `order.txt` 顺序使用 Lean 4.36.0 的 `-j1 -DwarningAsError=true` 编译。模块末尾列有 `#print axioms`，只依赖标准三项。
