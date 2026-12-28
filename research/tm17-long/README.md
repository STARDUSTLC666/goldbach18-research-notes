# Long17 为什么在 98 这一行失效

**Lean 已证明这张 17 态表不满足[空带搜索题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)。** 它在第 18,641,697 步停机。按题面，此时必须存在一个不超过 37,283,398 的偶数反例。Lean 证明了该区间的每个偶数（从 4 起）都有两素数分解，因而可以无条件排除这张表。其他 17 态表仍有可能。本研究没有证明强哥德巴赫猜想。

[官方公告 #15484](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484) 允许自定编码与检查顺序。错过某个数对本身不足以排除一张表。以下两条证明分别回答这张表为何偏离预期算法、它是否满足正式题面。

## 空带上最后一个标准数对

[LongInputs.lean](src/LongInputs.lean) 的 `TM17.Long.Checked.blankPairs` 刻画了**每一个普通转移时刻**可能访问的正数对。给定 i,j ≥ 1，空带能到达标准输入 (i,j) 当且仅当以下各项同时成立。

1. j ≥ 2，且 s = i+j 为偶数。
2. s 的任何素数分解 a+b=s 都有 b ≥ j。
3. s < 98，或 s = 98 且 j ≤ 9。

证明利用 [LongNext](src/LongNext.lean) 排除每段内部的其他标准入口，再沿到达 (89,9) 的路径，对剩余时间作强归纳。在同一行按右项递增。只有找到首对双素数才能换行。末端由 [rightNever](src/LongNever.lean) 封闭。`lost98` 证明 98 的最小右素数是 19，79+19 的标准入口从未出现。限制正数对很重要，启动中有右项为零的退化构型。

[LongRows](src/LongRows.lean) 的 `through96` 另证从 4 到 96 的 47 个偶数全部到达了各自最小右项的双素数出口。下表时刻均为已完成的普通转移数。k 表示右分隔零后连续的 1 的个数。D 是试除出口，B 是数对入口。

| 时刻 | 所处位置或事件 |
|---:|---|
| 69 | 首次到达正数对 B(2,2) |
| 11,638,768 | 报告 96 = 89 + 7 |
| 13,116,124 | 最后一个标准入口 B(89,9) |
| 13,523,196 | 右侧 9 的试除出口，因数为 3 |
| 13,523,399 | B(88,9,k=1)，分隔零后的 1 未与右块连在一起 |
| 15,265,516 | D(79,17,k=2)，再走 203 步得到 B(78,20,k=2) |
| 16,756,534 | D(67,29,k=4)，再走 251 步得到 B(96,4,k=1) |
| 18,641,692 | D(89,11,k=1)，再走 5 步到 E1 |
| 18,641,697 | E 读到 1，没有指令，停机 |

## 正式题面的反证和通用步数下界

* [Target17](src/Target17.lean) 保留 2026 年 12 月 28 日读取的公开 Lean 命题。`TM17.Rows.matchesGoal` 用 `Iff.rfl` 核对它和 `∃ M : Machine 17, Rows.BlankSpec M 0` 的一致性。
* [LongMetric](src/LongMetric.lean) 给出试除耗时和标记值的内核证书。[LongPath](src/LongPath.lean) 从空带启动后组合整带等式，包括出现非空后缀后的三次异常出口。[LongClause](src/LongClause.lean) 的 `exactHalt` 证明停机时刻唯一，`finiteObligation` 把这张表的完整规格化为有界反例的存在性。
* [LongRefuted](src/LongRefuted.lean) 的 `machineInterval` 覆盖题目在停机时要求的 18,641,698 个偶数。`noWitnessAtHalt` 同时给出停机和界内无反例。`long17Refuted` 的结论为 `¬Rows.BlankSpec table 0`。
* [LongCutoff](src/LongCutoff.lean) 把最后一块的可用区间扩展到 37,332,098，即低于 6110² 的最大偶数。任何满足同一步数条件的机器如果在 t ≤ 18,666,047 时停机，都会与此冲突。`haltLowerBound` 和 `livePrefix` 对任意态数、任意起始态成立。`filter17` 特化到 17 态初态 0，证明第 **18,666,048** 步仍存在配置。该步恰好停机也满足此必要条件。

### 如何在 Lean 中验证有限区间

[Defs](src/Defs.lean) 用自然数的二进制位表示集合。[Sound](src/Sound.lean) 证明周期掩码会标出小素数的所有倍数。对大于等于 2 且小于筛限平方的数，合数必有小于筛限的素因子。于是每个未标记的位置都是素数。将可用位集按各个已认证素数平移、取并，若覆盖目标偶数位集，即可为每个目标取出两素数分解。

[PrimeLists](src/PrimeLists.lean) 证明筛子覆盖所需的小素数，并核验加数表。4 至 382 用小表直接求和，384 至 8190 用筛限 100。8192 起划分 72 块，每块 262,144 个偶数，筛限 6110。`BitRange0` 至 `BitRange17` 每份用 `decide +kernel` 核验四块。[LongBits](src/LongBits.lean) 合并各段。计算时最后一块补齐整块宽度，取素性结论时仍需逐项满足严格平方上界。

## 表和编码

```
1RK1RA_0LE0RB_0LJ1LC_1RO0RO_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RO_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LP1LQ_0LC1LP_0LA1RM
```

A 起始，B 入口，E1 无转移。每行先列读 0 的动作，再列读 1 的动作。用 `TM17.Long.pair p q` 记原始输入，状态 B，读头相对坐标为 0，只有 `{-p-1, -p} ∪ [1,q]` 上为 1。这个编码和 `TM17.pair`、`TM17.Split.pair'` 各自的编码不同。规定停止配置的时间为已完成的转移数，尝试执行无定义动作后 `run` 才返回 `none`。

## Lean 全称定理

核心名空间是 `TM17.Long`。令 `T(n) = TM17.Split.testTime n`，`d(n) = n / n.minFac` 为最大真因数，`X(p,q) = T(p)+q+3+T(q)`。以下整带等式均固定了执行的确切步数。

| 条件 | 结论 | 步数 | 定理 |
| --- | --- | --- | --- |
| 空带 A | 到达 (2,2) | 69 | `boot` |
| p = 1 | 到达 E1，下一次尝试返回 none | 1 | `pathOne`, `boundary` |
| p ≥ 2 合数 | (p−1,q+1) | T(p)+5(d(p)−2)+2p+12 | `leftComposite` |
| p 和 q 都是素数 | (p+q,2) | X(p,q)+2(p+q)+15 | `merge` |
| p 素数，q ≥ 2 合数 | (p−1,q) 的右分隔 0 后多一个 1 | X(p,q)+5(d(q)−2)+2p+q+11 | `rightComposite` |

`LongBase` 的 `check` 从 n−1 递减尝试因数直到首次整除，D 出口标记长为 d(n)−1。左侧为素数时，`rightEntry` 经 q+3 步开始右侧的完整试除。两侧均能处理 2。

`LongFront` 和 `LongMoves` 中的 `pairZ p q l r` 在左侧两枚 1 之外保留三个 0，右侧 q 枚 1 后保留一个 0，外部串 l、r 均按由近至远排列。`leftPairZ` 保留 l、r。`rightZ` 保留 l，将 r 替换为 `true :: r`。`doubleZ` 的前提为右串 `false :: false :: r`，合并后右串为 r。这两个额外的 0 不能在非空右尾上无条件省去。

## 每次从标准入口出发，下一次标准入口是什么

这一分类在每个中间时刻都成立。只需 p ≥ 1、q ≥ 2。

* `firstLeft` 和 `firstMerge` 证明左合数下降、双素合并的表中时间就是首次正步到达任何标准数对的时刻。中途的试除访问 B0，纸带不符合标准数对。
* `rightNever` 证明左素数且右合数时，出发后的每个时刻都到不了任何 `pair i j`，其中 i ≥ 1 且 j 任意。此结论不依赖总和或停机假设。特别地，`miss89` 适用于 (89,9) 的全部后续时间。
* `lastUnit` 证明左项为 1 时没有下一次访问。`firstBoot` 证明从空带出发，右项正的首次标准入口在第 69 步。这里正右项条件有必要，第 24 步可读出退化的 (3,0)。

### 逐步证明

`LongWatch` 在证明中附加一个检查。离开 B0 前，如果整带恰好符合标准数对，就验证此数对是否被允许。它保持原 17 态表不变。由 `Track.allowed`，任意通过检查的段落中，所有早于段尾的标准访问都满足许可条件。

`LongGuard`、`LongGuardMoves` 和 `LongGuardTail` 对试除、回写和额外右尾的第三次试除逐段证明这一性质。试除进位时左侧含间隔的两个 1，重试时左侧至少有三个 1。两者都区别于标准输入仅含两个相邻 1 的左侧。第三段试除、回写与长度 1 的异常停机公式见 [LongTail.md](LongTail.md)。

`LongNever` 给出右分隔 0 后有正长连续 1 的纸带族。每个成员经过正步数后要么在 E1 停机，要么仍属于这一族。整个段落都不允许出现任何标准数对。按观察时间强归纳可知，之后的全部时间都不会出现标准入口。对于最初的干净输入，只允许自身通过检查。如果它曾在首次异常回写之前再次出现，确定性会让该输入周期性地重复到回写之后，与前述结论矛盾。`LongNext` 用相同的监测方式证明另外两条分支的首次访问。

## 另一种证明，利用停机分隔零构造见证

`wrongAtReturn` 判明规定的回写时刻与正确下降目标的右块末位不同。更强的结论来自比较停机配置。

* `missOdd` 证明对每个奇合数 q，(3,q) 无论运行多久也到不了 (2,q+1) 或 (1,q+2)。从 (3,q) 经两次右拒绝再遇 E1，右块长度保持为 q。两个候选目标若被访问则会在不同位置留下分隔 0，与确定性矛盾。
* `blockMiss` 适用于任意素数 p 及满足区间 [q,q+p) 全为合数的 q ≥ 2。此时每次左合数下降才增长右块，每次左素数只在右尾前加一个 1。令 c(p) 表示 2 到 p 之间的合数个数，实际停机时右块长 q+c(p)。从任意 1 ≤ i < p、i+j=p+q 的干净目标 (i,j) 出发，停机时右块长 j+c(i)，严格更长，因为跳过的左项包含素数 p。因此任何正步数均无法到达这些目标。
* `arbitraryMiss` 证明对每个素数 p 都有任意大的 q 满足上述障碍且 p+q 为偶数。给定下界 b，取 N=b+2p、q=N!+p，区间中的每个数 N!+d 都能被 2 ≤ p ≤ d < 2p 整除。这项结果涉及任意输入，不能推出空带必然访问这些输入。


## 可用在下一张表上的充分条件

[Reach17](src/Reach17.lean) 允许多种纸带表示同一个数对，按空带的实际访问限制需要验证的转移。`AtPair` 记录已到达配置、已处理的更小偶数、同一行已排除的更小右项和步数预算。只需证明从某个这样的入口开始，在每个符合条件的可达配置上，要么当前行确实无分解且机器最终停机，要么有严格更晚的入口，换到更大的偶数或者增加当前行的右项。`one`、`two`、`merge` 分别处理走一格、略过偶数右项和普通换行。跨多行需要证明跳过的偶数都有分解，并维持步数预算。

[Right17](src/Right17.lean) 的 `Jobs` 分开列出启动、到达中点后的处理、左拒绝、右拒绝和双素数换行。`submitGoal` 把这些前提直接接到公开目标。尚缺一张同时满足全部前提的表。

对从小到大枚举右项、在中点允许停机的设计，可以大幅缩小最棘手的右拒绝分支。若 p 是素数，q 是合数，2 ≤ q < p，p+q 为偶数，且尚无更小右项的双素分解，则必有 **p+q ≥ 98、p ≥ 83、q ≥ 9 且 q 为奇数**。`example98` 和 `example83` 给出 (89,9) 和 (83,15) 两个算术边界例子。第二个例子只见证算术范围，不表示 Long17 访问了它。这样的输入允许直接走到 (p−2,q+2)，因为 q+1 是大于 2 的偶数。该条件对任意大小的输入成立。

证明先用 4 到 96 每行都有右项至多 7 的分解排除小总和。若 p < 83 且 q < p，总和至多 164。对剩余行验证存在右项至多 19 的分解，即得 q ≤ 19。另一方面总和至少 98，故 q ≥ 16。奇数 17 和 19 都是素数，矛盾。计算只用于这两个有界子问题。

## 受限搜索和独立复算

[两格障碍与六格搜索](controls/README.md) 研究保留原试除核的局部修补。[LastTwo17.concrete](src/LastTwo17.lean) 是与状态数无关的 Lean 必要条件。若给定两种合数出口都要求首次 B0 直接达到指定的下降编码，则至少有一条轨迹必须读到右侧后缀，或先读出左侧前缀再回到末两格附近，后一种仅回程就需要至少 n+2 步。新题允许改变这些设计。

另用 C++ 和 Python 对控制表作有限搜索。在 12 个指定转移格中最多改 6 格，并允许 5 个控制状态一致改名，去重后共 10,221,991,814,229,450 张有标号表。按访问到的未定指令分支，对未读指令的所有补全一起计数。通过 11 项自选限时测试的 720 张表分成 6 个改名类。[FamilyIndex](src/FamilyIndex.lean) 的 `byKind` 对 6 个代表分别给出唯一停机时刻和不符合题面的证明。`allImages` 把结论推广到保持初态与指令的状态映射。**哪些表通过测试、去重后的表数和分组来自程序枚举。** 未通过自选测试的表依然可能满足新题。

| 代表表 | 内核验证的停机步数 |
|---|---:|
| [0](src/Family0.lean) | 18,628,517 |
| [1](src/Family1.lean) | 18,628,805 |
| [2](src/Family2.lean) | 18,635,251 |
| [3](src/Family3.lean) | 18,635,465 |
| [4](src/Family4.lean)，原 Long17 | 18,641,697 |
| [5](src/Family5.lean) | 18,641,911 |

[FamilyCore](src/FamilyCore.lean) 证明固定的 11 态试除核对其余 12 个转移格没有依赖。它的结论仅涉及试除入口到出口。[FamilyTrace](src/FamilyTrace.lean) 在两次试除之间逐步核验普通指令，每次进入试除前核对全带，并引用已经证明的试除耗时与输出。6 张代表表共用 [FamilyPlan](src/FamilyPlan.lean) 的 247 次试除记录，每张表有各自的间隔和总时间。证明不要求信任生成这些记录的 Python 程序。

`audit.py` 逐格核对 Lean 表和 Python 表，核验 552 组输入及四段连续合数示例。`AuditTail.py` 另验 3,280 组后缀样例和三次异常出口。`Long17.py` 用绝对坐标逐步复算，停机时读头在 103。Lean 定理使用相对坐标。`cutoff.cc` 的线性筛和 `cutoff.py` 的位集检查独立复算到 37,283,398。两者还找到该区间所需的最小统一较小素数上界 997，首次需要它的是 27,789,878。这项最优性仅作程序记录，以上 Lean 证明没有采用程序输出作为假设。

## 另外两种编码

* [Gap17](variants/Gap.md) 把右数拆成两个由零隔开的 1 串。左素数分支会合计两段做完整试除，左合数分支也能正确下降。给出一种至多跳过两行的合并，以及跳过的数已知有分解的部分条件。右合数分支会把原左项留在左侧，转去搜索更小的局部任务。这个具体版本从 A 空带启动后无限左移。
* [Sparse17](variants/Sparse.md) 用 5 个 1 之间的距离编码任意大的正数对。完成左右试除后仍允许自由填写 9 格。在这整族中，只有 C、D、J、P 四个起态有可能避开已证明的空带漂移。已写出的具体控制在左合数时正确下降，右侧两种出口却汇入相同后续处理。

这两张表提供可复用的局部程序。它们的空带漂移不能单独判定正式的停机等价。

## 复验

Lean 4.36.0，Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。先在已构建的 Mathlib 环境中将 Mathlib 及其依赖的绝对路径放入 `LEAN_PATH`。以下命令在本目录运行。`check.sh` 在临时目录中编译，再用 `leanchecker --verbose` 逐一重放 [63 个模块](order.txt)。省略 `JOBS=3` 可顺序执行。参见[主重放记录](logs/check.log)。第二个脚本可独立检查充分条件，含 5 个共享前置模块及 Reach17 和 Right17，详见[单独记录](logs/route.log)。第三个脚本检查两种新编码，含 9 个共享前置模块和 10 个新模块，详见[编码重放记录](logs/variants.log)。三个脚本合计 75 个不同的模块。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
JOBS=3 bash check.sh
bash check-route.sh
bash check-variants.sh
```

下列步骤独立核对源码生成和有限计算。使用 Python 3.10 或以上和支持 128 位无符号整数的 C++17 编译器。`replay` 使用已保存的六格搜索通过表，改为 `full` 可从头枚举。

```bash
set -euo pipefail
python3 -B metric.py | cmp - src/LongMetric.lean
python3 -B route.py | cmp - src/LongPath.lean
python3 -B emitRows.py | cmp - src/LongRows.lean
python3 -B family.py | cmp - src/FamilyPlan.lean
for i in {0..5}; do python3 -B family.py "$i" | cmp - "src/Family$i.lean"; done
python3 -B AuditGap.py | diff -u logs/Gap.log -
python3 -B variants/Verify.py | diff -u variants/Verify.log -
python3 -B audit.py | diff -u logs/audit.log -
python3 -B AuditTail.py | diff -u logs/AuditTail.log -
python3 -B Long17.py | diff -u logs/Long17.log -
python3 -B cutoff.py | diff -u logs/cutoff.log -
d=$(mktemp -d)
g++ -O3 -std=c++17 cutoff.cc -o "$d/cutoff"
"$d/cutoff" | diff -u logs/cutoff.cc.log -
bash controls/verify.sh replay
```

试除核改编自 skayla2007 和 OpenAI Codex 的 Apache-2.0 构造。来源、改动与第三方贡献详见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。


