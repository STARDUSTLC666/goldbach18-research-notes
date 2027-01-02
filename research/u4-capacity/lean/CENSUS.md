# U4 第三十八版 · 37 个精确极值与主特征方法的适用范围

[全部极值与 219 的差距](CASES.md) · [普通上界的精度](GoldbachCensusCost.lean) · [无限推广的后果](GoldbachCensusFinal.lean#L74) · [上版](ECHO.md) · [Goldbach.tech 原题](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

**这次证明了一个推广条件，尚未证明能无限推广。** 对 $C=0$、$N=420k$、$420\le k\le456$，37 个样本的全特征最大删除数都恰好等于只要求主特征时的最大值。若对某个固定 $C\ge0$，无穷多个偶数上都存在一组通过全特征检验的替换达到主特征最大值，则 U4 为假。反过来，若 U4 成立，这两个极值在大目标上必须显著分离。

一般 U4 仍开放。以下结果没有使用 GRH。有限样本给出可复算的整数证书，一般结论依赖充分大这一条件，未估算起点。

## 1. 定义与计数尺度

设 $P$ 为小于偶数 $N$ 的素数集，删去 $D\subseteq P$，补入 $A\subset[2,N)$ 中的合数，要求 $|D|=|A|=K$。集合 $(P\setminus D)\cup A$ 中任意两数相加都不等于 $N$，包括同一个元素使用两次。

固定 $C\ge0$，写

$$
L=\log N,\quad \ell=\log L,\quad T=\sqrt N\,L^C,\quad b=\lfloor T\rfloor,
\quad J=N/L^2,\quad V=N\ell/L^2,\quad F=N\ell^2/L^3.
$$

全特征条件要求对所有 $1\le q\le\sqrt N$ 的每个狄利克雷特征 $\chi$ 都有

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le T.
$$

U4 要证 $K\ll_C F$。只要求各模数的主特征时，条件化为 $A,D$ 中与 $q$ 不互素的两个计数相差至多 $b$。其余替换条件保持不变。下文的“主特征可行”与“全特征可行”都包含等量替换和无互补对。

## 2. 一个由 $N,C$ 单独决定的整数

对每个素数 $p\le\sqrt N$，把小于 $N$、最小素因子为 $p$ 的所有合数放入第 $p$ 行，行长记作 $m_p$。定义

$$
R=\sum_{p\le\sqrt N}\min(b,m_p).
$$

各行起初包含任意重数的合数。按最小素因子分组可避免将一个数重复计入多行。对充分大的每个 $N$，[上下界](GoldbachCensusAsymptotic.lean)给出

$$
R=(4(C+1)+o(1))V .
$$

为解释整数 $R$ 的意义，令 $\tau$ 为小于 $N$ 的素数中互补对的组数。按 $p\le N-p$ 数一次，若 $N/2$ 本身是素数也计一组。令

$$
c_C=48\cdot 6\cdot2097152\,\big(2(C+264)+12\big)+590.
$$

对每个固定 $C$ 及充分大的偶数 $N$，以下各条同时成立。

| 问题 | 已证结论 |
| --- | --- |
| 最少要删多少个素数才可能打断全部素数互补对 | [精确下限](GoldbachCensusPairs.lean#L27)是 $\tau$，先删每对较小的一端即可。 |
| 中间的整数能否逐个实现 | 对每个 $k+c_C F\le R$ 的非负整数 $k$，[主特征可行当且仅当](GoldbachCensusReserve.lean#L63) $k\ge\tau$。 |
| 主特征可行的最大值有多大 | 上界为 $R+\pi(\sqrt N)$。若 $\tau\le R-c_CF$，可达到 $\lfloor R-c_CF\rfloor$。 |
| 如果这个 $N$ 上至少存在一组全特征可行替换 | [可构造](GoldbachCensusRepack.lean#L64)一组主特征可行替换，大小至少 $R-c_CF$。原来的删除集与补入集各至多损失 $(c_C+1)F$ 个元素。允许补充新元素。 |

这里对每个充分大偶数给出逐点结论。若 $\tau>R-c_CF$，表中第二条的可实现区间为空。没有断言所有充分大偶数都存在全特征可行替换。

### 为什么各行的额度可以同时用

1. **剔除过小的素因子。** 去掉最小素因子不超过 $y_0=\sqrt N/L^{C+268}$ 的行。这些行对截断和 $R$ 的贡献总和至多 $12N/L^4$。剩下的合数都恰有两个素因子，按重数计算。
2. **消除两端重复占用额度。** 取 $z=4\sqrt N/L^{C+1}$。删去两个素因子都不超过 $z$ 的乘积，至多损失 $576N/L^4$。对每个模数 $q\le\sqrt N$，能作为剩余元素因子的素数中至多有一个整除 $q$，因为 $y_0^2\ge\sqrt N$ 且保留的素因子严格大于 $y_0$。若该因子不超过 $z$，它一定是最小素因子，直接受行额度控制。若大于 $z$，除去它所得的素数至多有 $\pi(N/z)\le b$ 种。这就[同时控制了全部主特征](GoldbachCensusLimited.lean#L41)。
3. **剔除互补冲突。** 从剩余候选中删去 $N-x$ 为素数或仍在大素因子候选集中的 $x$。利用已有的逐行双余数筛权，避开每个小素数处的 $0$ 与 $N\bmod p$，把[这部分损失](GoldbachCensusAvoid.lean#L52)控制在 $O_C(F)$。此处[直接估计候选集](GoldbachCensusSieve.lean)，没有要求先给出通过全特征检验的替换。
4. **按行补足。** 每行最多取 $b$ 个。可以事先指定一组已经在剩余范围内且不超行额度的元素，并在补足时全部保留。[同一批补入数](GoldbachCensusReserve.lean#L25)适用于任何已打断全部素数互补对、大小合适的删除集，其子集适用于更小的删除数。

对于已有的合格替换，第 $p$ 行最多有 $b+1$ 个。把上述损失估计应用到它自己的补入集，再在每行至多另去掉一个，就能[将余下部分嵌入补足后的集合](GoldbachCensusExtend.lean#L77)。对全特征可行替换，已有的素数表示数上界保证必须保留的删点只有 $O_C(F)$ 个，因而可以相应地扩大或缩小删除集。这一步只保证补足后的主特征条件。

## 3. 一张普通模数清单需要多少项

对 $Q\subseteq[1,\sqrt N]\cap\mathbb N$，用 $s(Q)$ 表示与所有 $q\in Q$ 互素、剔除中点的合数候选按互补对去重后的组数。普通相加上界为

$$
B(Q)=s(Q)+\sum_{q\in Q}\big(b+\omega(q)\big),
$$

其中 $\omega$ 计不同素因子。每个合法替换满足 $K\le B(Q)$。设 $D_0=\sqrt N/L^{C+2}$，这个实数只用来表示模数数量的尺度。

- [所有清单的下界](GoldbachCensusReserve.lean#L73)为 $B(Q)\ge R-c_CF$，即使还不知道该偶数能否完成等量删除，也成立。证明使用上节的补入集合本身，它没有内部互补对，且每个模数上的非单位数至多为 $b$。
- 取 $Q_0=\{p:m_p>b\}$，[这张清单](GoldbachCensusCost.lean#L53)满足 $|Q_0|\le24D_0$ 且 $B(Q_0)\le R+F$。
- 给定任意固定实数 $B$，对充分大的偶数，[任何达到同量级误差的清单](GoldbachCensusCost.lean#L65)都满足

$$
B(Q)\le R+B F \quad\Longrightarrow\quad |Q|\ge D_0/8388608.
$$

因此，在普通相加公式内，将上界逼近 $R$ 到 $O_C(F)$ 的精度需要 $\Theta_C(\sqrt N/L^{C+2})$ 个模数。这个结论不包括任意加权筛法、任意非主特征组合或其他排除证明。尤其是 $R/F$ 随 $N$ 增大而发散，精确掌握普通主特征上界仍然不能证明 U4。

**数量下界的证明。** 令 $y=\sqrt N/L^{C+1}$。暂时只保留最小素因子大于 $y/4096$ 的合数。在 $y/4096<p\le y/32$ 的区间，足够多的素数行各有至少 $2T$ 个候选，可以直接取第二因子大于 $\sqrt N$ 的素数。在扣除被截去的小行后，[未逐行限制的候选总数](GoldbachCensusCrop.lean#L64)仍至少为 $R+J/256$。去掉互补冲突的代价为 $O_C(F)$。每增加一个模数，至多去掉 $16384T$ 个候选。于是有[显式不等式](GoldbachCensusCost.lean#L28)

$$
R+J/256\le B(Q)+16384|Q|T+(c_C-588)F .
$$

因为 $F/J=\ell^2/L\to0$，对固定常数可以将误差压到 $J/512$ 以内。再用 $J/T=D_0$ 即得上面的数量下界。常数未优化。

## 4. 无限推广会怎样

[分离定理](GoldbachCensusFinal.lean#L61)证明，假设 U4 成立，对每个固定的 $C\ge0$ 和每个 $\delta>0$，充分大时，任何全特征可行替换的删除数 $K$ 都满足 $K<\delta k$，其中 $k$ 是同一目标上某个主特征可行的删除数。原因是全特征的目标上界为 $O_C(F)$，而同一 $N$ 上可构造的主特征替换具有 $V$ 量级的规模。

所以[如果存在无穷多次同极值](GoldbachCensusFinal.lean#L74)，就能否定 U4。这里要求极值由实际通过全特征检验的替换达到，不允许把两边的空可行集都人为记作零。37 个整数样本没有证明无限性。

本版还给出了[等价表述](GoldbachCensusFinal.lean#L35)。考虑上节按行构造的、大小至少 $R-c_CF$ 的主特征可行补入集 $U$，其具体限制见 [reserve 定义](GoldbachCensusReserve.lean)。U4 等价于证明每个全特征可行补入集 $A$ 与每个这样的 $U$ 都满足

$$
|A\cap U|\ll_C F.
$$

一个方向由 $|A\cap U|\le |A|$ 直接得到。反向使用补足定理，针对每个 $A$ 选出一个 $U$，使 $|A\setminus U|\le(c_C+1)F$。尚未证明交集上界。把保留下来的大集合直接当作通过全部检验的集合，会遗漏非主特征的约束。

## 5. 复核

[有限数据与证书解释](CASES.md) · [验证范围](census-verification.txt) · [公理报告](census-axioms.txt) · [内核重放](census-kernel.txt) · [校验清单](census-SHA256SUMS)

使用 Python 3.11 以上版本，保持断言开启。以下将 `$src` 替换为实际的 `lean` 目录。前 3 条 Python 命令只需要标准库。最后一条要在已有的 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 项目根目录运行。

```powershell
$src = 'E:\U4\lean'
py -3.13 -B "$src\check_census.py"
py -3.13 -B "$src\audit_census.py"
py -3.13 -B "$src\verify_census.py" --static
py -3.13 -B "$src\verify_census.py" --kernel
```

沿用第三十六版的 [OpenAI 有限依赖](OPENAI-REVIEW.md)。从研究分支单独检出时，对验证脚本补充 `--openai-lean` 指定上游固定版本的 `lean` 目录。离线包已随附原始依赖。脚本默认重建 73 个构建模块，`--kernel` 追加本版 22 个模块的内核重放。`--separate` 会将第三十五版及以前的 322 个文件逐个构建。本次复用上版 51 个已核对构建输入的模块，没有重新单独编译这些旧文件。
