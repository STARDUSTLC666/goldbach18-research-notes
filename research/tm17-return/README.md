# Cap17 的右合数回撤与试除上限

**从给定的左右候选入口出发**，这张 17 态表可以先完整试除右项，再把失败的奇数对 (p,q) 改成 (p−2,q+2)。如果新两项都为素数，它能顺利换行。新左项只试到 3，因此也有误判。[上限障碍](src/CapLimit.lean)证明，单独把 3 调成更大的固定常数，仍有任意大的偶数行会触发同类误判。

[官方空带题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍然开放。这里没有从空带接入搜索的证明，也没有完整的左合数下降和失败停机证明。结论只适用于指定试除入口及其后续轨道。

## 表和入口

A 到 Q 编号 0 到 16。每行依次列出读 0、读 1 的动作，C0 无指令。表由 [CapBase.table](src/CapBase.lean)、[CapLine.ctl](src/CapLine.lean) 和 [CapTransit.roll](src/CapTransit.lean) 复合得到。Lean 中名称为 `TM17.Cap.machine`。

```text
1RI1RA_0LC1RB_---0LF_1RM0RN_1LK1RE_0LG1LF_1LG1LH_0RA1RJ_0RD0RL_0RE0RJ_0RB0LF_1RB1RL_0LO0RL_1LP1LM_1LQ1LB_0LN0LN_0LP1LQ
```

以 [j] 表示 j 个 1，状态字母位于所读格的左边。外侧可补零。右项 q = u+v+2，第一段 [u+1] 非空，第二段 [v] 可空。d 为左项的试除上限，1 ≤ d < p。

```text
entry(p,d)    [p−d] 0 [d] B0 [u+1] 0 [v] 0
gate(p,a)     [p−a] 0 D[a] 0 [u+1] 0 [v] 0
```

[CapTrial.trials](src/CapTrial.lean) 对任意上限证明，a+1 正是不超过 d 的最大正因子。只要合数在 2 至 d 内有因子，a=0 就等价于素性。该证明允许 D、M、N、O、P、Q 六行任填，适用于任意有限外侧串，时间由 `trialCost` 递归给出。

## 右侧试除、回撤和重置

1. [startRight](src/CapLine.lean) 证明左项通过时，L 与 B 依次扫过右侧两段，q+1 步后以 q−1 为初始上限，完整试除 q。若两项均为素数，右项试除结束后仅需三步到达 `entry(p+q,q)`，新右项为 2。若 p+q 为偶数，新左项必能被 2 整除。`nextEven` 证明下一次检测一定发现一个非平凡因子。此段仅固定 D0、M0、M1 和 O1，另外八条控制指令仍可改变。
2. [rightComposite](src/CapTransit.lean) 假设 p 是至少 7 的奇素数，q 是奇合数。记 a+1 为 q 的最大真因子，有 a≥2。机器保留这次失败时右段中的分隔符，用 q−a+10 步回到 `entry(p−1,2)`，右项为 q+1。p−1 是偶数，只试 2 就足够。再用 `time(p−1,2)+10` 步得到 `entry(p−2,3)`，右项是 q+2，其参数为 (q−a+1,a−1)。
3. `recoverAndReset` 证明如果 p−2 和 q+2 都是素数，则能从原数对通过上述路径接到下一行。所有步数都计入。外侧纸带由 `view` 解释为读头相对坐标上的整数函数。

## 为什么固定上限会漏检

给定任意上限 B 和任意下界 L，令 m=4·(B+10)!。[CapGap.bigGap](src/CapGap.lean) 使用 Mathlib 的狄利克雷等差数列素数定理，取充分大的素数 p>L 满足

```text
p ≡ m+1  (mod m(m−1)).
```

m 为偶数，m+1 与 m(m−1) 互素。于是 p−1 是 m 的倍数，p−2 是 m−1 的倍数且严格大于 m−1。所有 2 到 B+10 的整数都整除 p−1，没有一个能整除 p−2。与此同时，p+i 在 1≤i≤B+9 时能被 i+1 整除，且商至少为 2。

因此在偶数行 p+9 上，按右项 2 至 8 递增检查时，左项全部为合数。第一个左素数恰为 p，右项 9 是合数。下一对奇数是 (p−2,11)，左项仍为合数，但 11 为素数。这对仍位于 p−2>11 的搜索范围内。

* [boundedReturn](src/CapLimit.lean) 量化了上述八条控制指令、11 的所有合法分段和所有 1≤d≤B。只要回撤进入规定的 `entry(p−2,d)`，就会误把该数对当作双素数换行。B 也可以取只依赖于右项 9 或其因子 3 的任意固定值。
* `earlyExit` 进一步证明，具体表在给定的 (p,9) 入口上确实执行回撤并错误重置。没有声称这张表从空带可达这些入口。上述结论排除了这类固定上限的逐对判定，其他编码、保留额外除数信息的控制器和随左项变化的上限不受此结论排除。

## 两个对照样例

[独立程序](audit.cpp) 用绝对坐标逐条执行转移，并比对每个阶段的完整非零纸带。下表起点为给定的 (p,9) 输入，初始试除上限为 p−1，u=7、v=0。

| 行 | 回撤结果 | 完成回撤步数 | 到达下一行步数 | 判断 |
|---|---|---:|---:|---|
| 148 | 137+11 | 1,541,710 | 1,601,169 | 两数均为素数 |
| 220 | 209+11 | 5,308,904 | 5,444,227 | 209=11×19，误判 |

220 有 197+23 这一分解。这里失败的是候选判定。另核对了 990 次带上限试除和 1,568 个分段回撤输入。以上有限测试均独立于全称证明。

## 复核

使用 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，包括 `Mathlib.NumberTheory.LSeries.PrimesInAP`。预先将构建好的 Mathlib 和依赖的绝对路径置于 `LEAN_PATH`。在本目录执行以下命令。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -Wall -Wextra -Werror -O3 audit.cpp -o "$tmp/audit"
"$tmp/audit" | diff -u logs/audit.log -
```

[check.sh](check.sh) 用临时目录干净编译 7 个模块并逐一运行 leanchecker。[内核复核记录](logs/check.log)和[数值复核记录](logs/audit.log)随包提供。来源与改动见 [NOTICE](NOTICE)。
