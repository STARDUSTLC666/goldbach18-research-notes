# 联合筛的全称界与首次筛空的必要条件

令 $n\ge4$ 为偶数。只考虑两个加数都至少为 2 的无序分拆。深度 $u$ 筛掉含有素数真因子 $p\le u$ 的加数，素数本身保留。`Frontier.Last n u` 表示到深度 $u-1$ 仍有分拆，到 $u$ 首次全部消失。

[Advance1553](Advance1553.lean) 证明所有这样的偶数都能通过深度 1552 的筛，所以首次筛空若存在，必为素数且至少是 1553。557 已排除。[AllNear](AllNear.lean) 进一步限制了最后一层能够删除多少分拆，见[末层容量](NearCapacity.md)。

## 对任意偶数成立的筛深改进

[WeightedPower](WeightedPower.lean) 把下面的结论推广到所有可能的首次筛空。一般取 $q=780000$，若 $3\mid n$ 可取 $q=390000$。

$$
n^{8(q+1)} < 2^{4039}(2^{4039}u^{39})^q .
$$

[WeightedLive](WeightedLive.lean) 给出逆向使用的充分条件，即对任意 $u\ge2$，一旦上述不等式不成立，筛至 $u$ 仍有分拆。较早的 $n^8<2^{4000}u^{39}$ 也应保留，新式在 $u>2^{q+1}$ 时才更强。详见[取整与指数推导](WeightedSpread.md)。

[WeightedAbundant](WeightedAbundant.lean) 进一步给出可变深度下的分拆数目。[SpreadTrigger](SpreadTrigger.lean) 把新界接到 R 表的 O 态三格触发条件。这一步调用了机器与算术的等价定理，不能据此独立排除触发。

## 深层素数必须足够分散

以下设 $n\ge 2^{20000}$，$b=\lfloor\log_2 n\rfloor$。取唯一的 $d$ 使得

$$
2^{4000}d^{39}\le n^8<2^{4000}(d+1)^{39}.
$$

在 $(d,u]$ 中仅保留真正删除了尚存分拆的素数，记为 $E$。如果 $u$ 是首次筛空深度，[WeightedLoss](WeightedLoss.lean) 的 `active_spread` 与 `active_spread_three` 给出

$$
\sum_{p\in E}\frac1p\ \ge\ \frac1C,\qquad
|E|\ \ge\ \frac{d+1}{C},\qquad
C=\begin{cases}195000&3\mid n,\\390000&3\nmid n.\end{cases}
$$

由 [WeightedSpan.active_gain](WeightedSpan.lean) 还有 $u>d\,2^{\lfloor(\lfloor\log_2d\rfloor)/(2C)\rfloor}$，以及 $d^{2C+1}<(2u)^{2C}$。这个结论利用了 [WeightedDyad](WeightedDyad.lean) 对区间 $(N,2N]$ 内素数的计数上界。它在极大的尺度上改善深度指数，仍离排除所有首次筛空很远。

## 修正因子的抵消

取 $W_d(n)=\prod_{5\le p\le d,\ p\mid n}(p-1)/(p-2)$，乘积只遍历素数。使用更严格的 `Clear` 条件，排除一切不大于 $d$ 的素因子，包括等于加数自身的素数。

* [WeightedBase](WeightedBase.lean) 给出至少 $W_d(n)n/(78b^2)$ 个满足条件的分拆。遇到两个禁余数重合时，补删当前集合中命中最多的非零类，借此恢复完整的下界因子。详见[证明](WeightedWindow.md)。
* 对每个 $d<p\le\sqrt n$ 的素数，[SparseUnion](SparseUnion.lean) 把两侧任一侧是 $p$ 倍数的分拆总数上界控制在 $5000W_d(n)n/(pb^2)$。对全部命中取并集上界。若发生筛空，[ActiveLoss](ActiveLoss.lean) 将每个初始分拆分配给使它首次消失的素数。因此两端同一个 $W_d(n)$ 可以抵消。
* 反过来，[WeightedAvoid](WeightedAvoid.lean) 证明，对任意预选的上述深层素数集合，只要其倒数和至多 $1/780000$，初始集合中至少一半分拆的两侧均避开所有选定素数。

这些是覆盖范围明确的筛法定理。通过筛选的加数还可能是合数。现有真正双素数连续核验区间为 $4$ 到 $540000016$，较小素数的最优统一上界为 1583。这个有限区间不蕴含强哥德巴赫猜想。

## 复验

本目录展示主要声明。完整的 Lean 源文件与导入顺序在 [sources.tar.xz](sources.tar.xz) 中，包内附逐文件 SHA-256。按[上级说明](../README.md) 准备工具链和绝对路径形式的 `LEAN_PATH` 后，在上级目录运行 `bash sieve/check.sh`。脚本把源码解压到新的临时目录，先检查散列，再按 `order.txt` 顺序编译。若另需逐模块重放，使用 `REPLAY=1 bash sieve/check.sh`。全量重新构建含有限证书，耗时可观。
