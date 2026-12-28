# R58 空带前缀与普通下降链的时间下界

本节是 #9250 的通用时间约束，Lean 命名空间为 `Goldbach18.Seed58`。记 $C(p,q)$ 为规定的数对构型，$H(l)$ 为输出构型。`Spec M s o z` 要求空带启动、数对更新、单位输出、输出停机和入口与停机态分离。`Cross49.Valid M o z` 只要求数对更新、单位输出和输出停机。

## 空带前缀至少需要多少步

令 $L(x)=\lfloor\log_2 x\rfloor$，$G(x)=x^2 L(x)L(L(x))$。存在与状态数、机器表均无关的门槛，对全部满足 `Spec` 的机器成立。

| 空带出发，经过 $n$ 步抵达 | 充分大参数下的结论 | Lean |
|---|---|---|
| 行首 $C(2+4m,2)$ | $G(m)\le1024n$ | [growth](new/SeedScale58.lean) |
| 停机输出 $H(l)$ | $G(l)\le262144n$ | [terminal_growth](new/SeedScale58.lean) |

只要表满足规格且该次抵达发生，耗时就有 $\Omega(x^2\log x\log\log x)$ 下界。**未证明机器会经过所有行首，也未证明存在任意长的停机输出。** 渐近门槛由素数计数估计的最终成立性引入，没有给出可直接使用的小数值。

### 任意有限参数的公式

$\pi(y)$ 表示不超过 $y$ 的素数个数。若 $m>0$，$0\le B\le m$，从空带到 $C(2+4m,2)$ 的时刻为 $n$，则

$$n\ \ge\ \max\{0,m-\pi(2+4m)\pi(B+1)\}\,(2+2m)B.$$

若从空带到 $H(l)$ 的时刻为 $n$，对每个满足 $2+4m<l$ 的 $m$ 也有同一公式。分别见 [finite_prefix](new/SeedBlank58.lean) 和 [finite_output](new/SeedEndpoint58.lean)。可对不同 $B$ 分别计算并取最大值。

1. 从 $C(a,2)$ 到 $C(a+2m,2)$，取 $2B\le a$。对于行号 $0\le j<m$，前 $B$ 个判断若有双素数触发，则存在素数 $p=a+2j-i$ 和 $q=2+i$，其中 $0\le i<B$。每对素数至多对应一个 $j$，故至多 $\pi(a+2m)\pi(B+1)$ 行可以提前触发。
2. 其余每行至少承担 $aB$ 步。前 $B$ 次普通更新里，第一项始终足够大，可用 R54 的改写距离下界。这里须处理题目的可达语义。R56 的 `bridge_strict` 保证这些更新的时间确实记在抵达下一行首之前。[SeedBudget58](new/SeedBudget58.lean) 从实际运行中抽出各段，再用时刻唯一性相加。
3. 取 $a=2+2m$。[blank_rows](new/SeedBlank58.lean) 证明这段运行的时间不超过指定空带抵达时刻。若抵达发生在构造出的后继之前，就迫使同一行首再次回到自身，与 R56 的 `no_loop` 矛盾。[must_pass](new/SeedEndpoint58.lean) 还证明任何更长的停机输出都包含该前缀。只假定启动到达 $C(2,2)$，没有把它假设成首次出现入口状态的时刻。

### 双对数因子从哪里来

[SeedCount58](new/SeedCount58.lean) 用 Mathlib 的 `Chebyshev.eventually_primeCounting_le` 导出，充分大 $x$ 时，只要 $2^s\le x$，便有 $\pi(x)s\le3x$。取

$$J=\left\lfloor L(m)/256\right\rfloor,\qquad B=J L(J).$$

充分大的 $m$ 下有 $B\le m$，$\pi(B+1)\le6J$ 且 $256J\pi(2+4m)\le3(2+4m)$。故前 $B$ 次可以提前触发的行不超过一半。代入有限公式便有 $m^2J L(J)\le n$，见 [blank_prefix](new/SeedBlank58.lean)。[SeedScale58](new/SeedScale58.lean) 处理了取整与参数换算。停机输出的推论选取 $m=\lfloor(l-3)/4\rfloor$，此时 $2+4m<l$。

## 连续普通更新的平均耗时可超过任意线性倍数

固定状态数 $k\ge2$ 及任意自然数 $A$。[SeedSlow58.slow](new/SeedSlow58.lean) 给出只依赖 $k,A$ 的正整数 $W$。若同一行的总和 $N$ 可被 $W$ 整除，下降区间从 $C(a+m,N-a-m)$ 到 $C(a,N-a)$，并满足

* $m\ge W$，$a\ge1$，$a+m+2\le N$。
* $N\le4(a+1)$ 且 $N\le4(N-a-m)$。
* 对每个 $a<i\le a+m$，$i$ 与 $N-i$ 不同时为素数，

那么任意满足 `Valid` 的 $k$ 态表均有这段运行，总时间 $n>A N m$。区间里不要求每一步单独超过 $A N$，所得下界作用于平均耗时。由 R56 的 `unique_time`，同样的起点与终点只有一个可达时刻。

**有实际满足前提的全双合数区间。** [SeedConcrete58.concrete](new/SeedConcrete58.lean) 对每个 $m\ge W$ 和任意门槛 $B$ 构造 $T>B$，$T>4m$。令 $N=2T$，则

$$C(T+2m,T-2m)\longrightarrow C(T+m,T-m),\qquad n>A(2T)m.$$

这 $m$ 个被检测数对的两项全为合数。取 $T=(W+4m+B+1)!$，对 $m<i\le2m$，$T+i$ 和 $T-i$ 都保留 $i$ 的最小素因子。R57 已证明可在同一条运行中选出任意多个高开销位置。本轮直接控制**总时间除以全部更新次数**，且每个充分大的区间长度都可实现。该构造从指定数对出发，未要求它位于空带轨迹上。

### 平均值的证明

记 $f(r)$ 为最小素因子，$H=\min(a+1,N-a-m)$，$c_k=1$（$k\ge7$）或 $10$（$2\le k<7$）。[SeedTrajectory58](new/SeedTrajectory58.lean) 从 R57 左右两段的共同素因子定理和越界记录计数出发，得到

$$H\sum_{a<i\le a+m}\left\lfloor\log_k \min(f(i),f(N-i))\right\rfloor
\ \le\ n+H c_k m.$$

这个和需要下界。对每个 $j=0,\ldots,J-1$，设 $X_j=k^{j+1}$，筛去能被不超过 $X_j$ 的素数整除的位置。若 $(k^J)!\mid N$，那么 $i$ 与 $X_j!$ 互素就保证 $N-i$ 同样与它互素。每通过一层，便可向左侧和式记一单位。见 [SeedLayer58](new/SeedLayer58.lean)。

用 $\varphi$ 表示欧拉函数。[SeedDensity58](new/SeedDensity58.lean) 对每个整数 $X\ge2$ 证明了

$$\frac{\varphi(X!)}{X!}\ge\frac{1}{e^4(1+\ln X)}.$$

* [SeedValuation58](new/SeedValuation58.lean) 用阶乘中素因子的指数和 $\ln(X!)\le X\ln X$ 得 $\sum_{p\le X,\ p\ {\rm prime}}(\ln p)/p\le2\ln X$。
* [SeedEuler58](new/SeedEuler58.lean) 对 $\delta>0$ 用有限欧拉积和积分检验得到 $\prod_{p\le X}(1-p^{-1-\delta})^{-1}\le1+\delta^{-1}$，乘积只取素数。
* 把指数从 $1+\delta$ 换回 1 时，每个因子的比值至多 $\exp(2\delta\ln p/p)$。取 $\delta=1/\ln X$，全部比值之积至多 $e^4$，再代入欧拉函数乘积公式。

[SeedWindow58](new/SeedWindow58.lean) 对任意起点的区间计数。只要 $m\ge(k^J)!$，每层至少含一个完整周期，丢掉最后不足一个周期的部分，保留的长度至少为 $m/2$。由此得到

$$\frac1m\sum_{a<i\le a+m}\left\lfloor\log_k\min(f(i),f(N-i))\right\rfloor
\ \ge\ \frac{\sum_{j=1}^J 1/j}{2e^4(1+\ln k)}.$$

调和级数发散，所以可令右端严格大于 $4A+c_k$，取 $W=(k^J)!$ 即得上述结论。[SeedLevels58](new/SeedLevels58.lean) 与 [SeedMean58](new/SeedMean58.lean) 还给出单个最小素因子在完整周期上的平均界。

复验入口见 [check.sh](check.sh) 和 [编译日志](logs/compile.log)。这些时间约束适用于满足相应规格的表。它们没有证明指定 R 起态原机满足该规格，也没有解决 18 态表的存在性。
