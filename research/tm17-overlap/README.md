# Overlap17 以两处初始标记越过第 98 行

同一张 17 态二符号表现在能在右侧试到合数时留在原行，并在两侧都为素数时把总和加二。状态 0 出发，仅在读头格和左边第二格写 1，机器第 80 步到达 (3,3)。此后连续推进 50 行。第 98 行先后排除了 (89,9) 和 (83,15)，找到 79+19 后继续到 100、102、104、106。机器自行生成后续各行，不需要提前放置右端标记。

**[官网空带任务](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍未解决。** 两处初始标记是额外输入。从真正的全零带出发，状态 0 第一步进入 N，从此一直向右。这张表没有停机指令。还有一项算术限制，右合数回退会跳过一个可能有用的奇数。下文精确刻画了这种跳过何时可能妨碍整行搜索。

## 物理表和编码

[OverlapCore.lean](src/OverlapCore.lean) 采用 A 至 Q 对应 0 至 16 的编号。每项先列读 0 再列读 1 的指令，依次给出写入值、移动方向和下一状态。

```text
0RN1RD_0LM1RB_0RO0LJ_0RQ1RK_1RE1RA_1RF1LM_1LH0LG_0LH0LI_0RE1RL_1LC1LJ_0RP1RK_0RL0RF_0RB1LG_1RN1RB_1LQ0RI_0LP1LJ_1LB1LO
```

候选 (p,q) 的读头在 B，指向下图方括号内的零。纸带按从左到右的方向列出，L、R 为额外的有限串。两端未列出的格子均为零。

```text
L  0 0 1 0  1^(p−1)  [0]  1^(q−1)  0 0  R
```

当 L、R 均为空时，纸带上的 1 相对读头恰在 −p−1、−p+1 至 −1、1 至 q−1。第 n 行从 (n−3,3) 开始。

**右侧试除借用左侧的两个格子。** 左侧为素数时，D 在中央读到 0。接下来的 D0、Q1、O0、Q1、O1、I1、L1、F1、M0 九步把中央左侧第二格写成 0，在原中央右侧第一格进入 B。随后 B 向右扫至右端。左移两格的分隔符使机器能够从 q−1 开始试除 q。

若 q 也是素数，D 到达右端，经 D0、Q0 再用两步启动对 n=p+q 的试除，从 q+1 开始递减。因为 n 是偶数，这一轮至迟在 2 处找到大于 1 的因数。借用左合数的回退路径就能到达 (n−1,3)，总和增加二。这样免去了早期方案中的 q=1 过渡。

若 q 为合数，机器探测右端空白，J 向左扫到刚刚左移过两格的分隔符，再把它左移一格并返回左端。在普通左合数回退时，机器直接把原中央左移一格。两条路径都用 J 完成返回，J 在行首遇到连续的零时重新建立左侧试除入口。

## 对任意输入规模成立的转移

设 T(p) 为完整试除步数，a(p) 为 p 的最大真因数减一，U=T(p)+q+8+T(q)。以下三条均在 [OverlapPair.lean](src/OverlapPair.lean) 证明，允许候选两侧带有额外有限串。

| 前提 | 下一候选 | 精确步数 | 定理 |
|---|---|---|---|
| p≥3 为合数，q≥2 | (p−1,q+1) | T(p)+a(p)+2p+9 | leftComposite |
| p≥5 为素数，q≥2 为合数 | (p−3,q+3) | U+a(q)+q+2p+7 | rightComposite |
| p、q 为素数，n=p+q 为偶数 | (n−1,3) | upTime(p,q) | cross |

换行时需要右端另有两格空白。对空白外部，[pad](src/OverlapRows.lean) 证明多保留这些零不改变无限带上的配置。由 [rows](src/OverlapRows.lean) 可知，任意 k 个连续偶数行拥有下面定义的搜索证书时，机器会连续推进 k 行，耗时由 blockTime 给出。

## 右合数跳过的候选与精确判据

令 ready(n) 表示从 (n−3,3) 开始的算术搜索能在 n 次判断内找到一对素数。每次左合数减一，右合数减三。若下一步会离开上表证明过的范围，搜索返回失败。ready(n) 成立时，[valid、oneRow](src/OverlapRows.lean) 把这个证书转成真实纸带运行。证书失败时，没有据此断言真实机器停机或不能换行。

[selector](src/OverlapRange.lean) 证明，对所有偶数 n≥6，ready(n) 成立当且仅当存在以下有序分解。

```text
n = a+b，a、b 为至少 3 的素数，且 b=3 或 a+2 不是素数。
```

原因是右合数回退时，p−1 为偶数，真正有风险的是 p−2。若分解的左数为 a，且 a+2 为合数，就不能从 a+2 跳过 a。反过来，若 a≥5 且 a、a+2 都是素数，a+4 必被 3 整除。于是想要跳过 a+2 而恰好落到 a 的路径也受到限制。Lean 中的 [extracted](src/OverlapRange.lean) 对实际选择过程做归纳，处理了包括 3 在内的边界情形。

* [ordinaryIff](src/OverlapRange.lean) 证明 n≡0 或 2 (mod 6) 时，ready(n) 与存在哥德巴赫分解等价。
* [exceptional](src/OverlapRange.lean) 证明，若 n 有分解却没有证书，必须 n≡4 (mod 6)，且每个分解 a+b 都满足 a、b≥5，a+2 和 b+2 同为素数。换言之，两项都是孪生素数对中的较小项。这里没有断言这样的 n 存在，也没有排除所有这样的 n。

## 计时与边界

[OverlapRun.lean](src/OverlapRun.lean) 证明种子的完整纸带形状、50 个连续行证书及真实全零带的去向。[Overlap98.lean](src/Overlap98.lean) 证明第 98 行的两次右合数回退。下面的时刻均从两标记种子开始计算。

| 累计步数 | 事件 |
|---:|---|
| 80 | 第 6 行 (3,3) |
| 10,142,650 | 第 98 行 (95,3) |
| 11,461,844 | 试到 (89,9) |
| 11,869,117 | 回退到 (86,12) |
| 12,332,096 | 试到 (83,15) |
| 12,664,723 | 回退到 (80,18) |
| 12,756,732 | 试到 (79,19) |
| 13,107,240 | 第 100 行 (97,3) |
| 15,223,570 | 第 106 行 (103,3) |

## 复核

使用 Lean 4.36.0、Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 和 Python 3.10 或更新版本。先在已构建的同版 Mathlib 工程中执行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"` 并确认各依赖使用绝对路径，再进入本目录运行以下命令。

```sh
set -euo pipefail
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

[check.sh](check.sh) 在临时目录严格编译并用 leanchecker 重放 [11 个模块](order.txt)。[编译与重放记录](logs/check.log) 列出关键定理依赖。独立的[绝对坐标模拟](audit.py) 校对物理表、累计时间和每个候选的完整纸带，记录见[模拟日志](logs/audit.log)。模拟只作有限复核，Lean 证明不依赖 Python。来源与许可见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
