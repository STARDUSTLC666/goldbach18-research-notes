# 16 态单行判定机，双标记普适，单标记有条件

给定任意自然数 n ≥ 5，在双向零纸带上预置两个 1，位置为 n−4、n−2，读头从 0 出发。**机器恰在 n 无法表示为两素数之和时停机。** 停机发生在 O 读到 0，若执行 t 步后停机，则 n ≤ t+3。奇偶 n 均适用。例如 n=11 真停机，n=10 产生 7+3。

同一台机器也可以只在 n−3 写一个 1。停机当且仅当 n−1 不是素数且 n 无双素分解。特别地，n ≥ 10 且 n ≡ 4 mod 6 时，单个 1 就足以判定有无分解。对奇数 n ≥ 5，单标记输入停机当且仅当 n−2 不是素数。单标记停机时 n ≤ t+2。

**限制**　每次运行只检查给定的一行。全零带从初态出发会一直向右写 1。全体偶数输入中存在停机者等价于存在强哥德巴赫反例，但尚未让一个全零带运行逐行检查。没有解决网站的 16 态空带任务，也没有证明强哥德巴赫猜想。

## 构造

以 dukedomlyx 的 [17 态验收代码](src/TmGoldbach17BlankSearch.lean) 为基础，将 B0 改为 0LM，删掉 C，把 D0 改为 0RN。R97 已考察过这个选择的右试除入口与换行冲突。本次利用成功之后持续右移的行为，在限定输入上得到精确的单行判定。

下表的行序为 N A B D E F G H I J K L M O P Q，跳转目标沿用原始字母。供程序直接读取的 [table0.txt](table0.txt) 统一改成 A 到 P，对应编号 0 到 15。每段依次是读 0、读 1 的动作，横线代表缺失转移。

```
1RN1RB_0RK1RA_0LM1RB_0RN1LP_0LJ0RP_1RF1LM_0LH0LG_1LI1LH_0RA0RL_0RJ0RP_0RN0RD_0RF1RL_0RB1LG_---1RB_1LQ1RP_0LE0LO
```

双标记先构造 (n−2,2)。左合数时首项降一，左素右合时首项降二，跳过大于 2 的偶数。若首项已降到 3 而右试除仍失败，任何可能由 2 开头的分解也可交换两项，因此已无解。成功时进入 N，头下至右方全为零。此刻往左依次能读到三个 0、q−1 个 1、一个 0、p−1 个 1，其中 p 是所有有序分解的最大首项，q 是最小次项。单标记从 (n−1,1) 出发，若首项为素数，机器会直接进入无限右移。首项为合数时退回双标记的标准入口。

## 两行输入的完整判据

把 n 编成 n−4 个 0 再接 1010。在第一行 n 与第二行 m 之间插入 g 个 0，其余纸带为空。若 n 是至少 6 的偶数、m 是任意不小于 6 的整数，[twoRows](src/PairConsecutive.lean) 给出精确条件。

> 机器停机 ⇔ n 没有双素分解，或 m−2+g 不是素数。

第一行成功后，左边只有三个 0 隔开旧结果。第二行的首次左试除若失败，机器回退时越过第一行存下的两个素数。若它们是 p、q，恢复后的和变成 p+q−1。首项已经是 3 时直接耗尽。其余情形从 (p−2,q+1) 开始，之后每一对的两项都至少为 3，无法用两个奇素数凑成奇数。若左试除通过，右项 2 也通过，机器向右写 1。

这解释了[两个 6 直接相接](src/PairGuard.lean)为何在 183 步后误停。更一般地，[stopEven](src/PairSerial.lean) 证明任意两个至少为 6 的偶数直接相接都会停机，第二行之后附加任何有限尾串也一样。

## 任意有界补零都不能修复

给定 B 和任意下限 L，[consecutive](src/PairConsecutive.lean) 找到大于 L 的相邻偶数 n、n+2。两者都有显式双素分解，却对全部 0≤g≤B 和任何有限尾串停机。补零长度允许依赖输入。

证明取充分大的素数 p，满足 p ≡ 1 mod (B+4)!。这样的 p 由 Mathlib 的 Nat.exists_prime_gt_modEq_one 给出。选 n=p+3 和 n+2=p+5。第二行首次测试的数为 p+3+g=(p−1)+(g+4)。因 g+4 是 (B+4)! 的因数，它是这个测试数的非平凡因数。详见[整除与补零证明](src/PairPadding.lean)和[回退证明](src/PairCollision.lean)。该结论只限制本表、本编码和有统一上限的零间隔。

一个较小的例子是 14=11+3 和 16=11+5。补 0、1、2 格时，首次测试 14、15、16，分别在第 4005、4661、4297 步误停。[绝对坐标程序](audit.py) 还复核了 1008 组两行输入和单行 5 到 42，见[有限检查记录](logs/audit.log)。运行命令为 `python3 -B audit.py`。

## Lean 复核

- [Pair16](src/Pair16.lean) 给出表及试除接口，[PairDescent](src/PairDescent.lean) 对首项作强归纳，[PairInput](src/PairInput.lean) 证明启动及单标记分支。
- [PairWeb](src/PairWeb.lean) 实现 Fin 16 与整数坐标双向纸带，证明成功后永不触发缺失转移。[PairMarks](src/PairMarks.lean) 的 doubleIff、singleIff、doubleBound、singleBound、blankNever 直接针对精确坐标。
- [PairSummary](src/PairSummary.lean) 中 optimal 给出最优素数对，modSix、oddRow 给出单标记推论，allEven 给出跨输入等价。[PairGuard](src/PairGuard.lean) 的 falseHalt 为拼接反例。

在已配置 Lean 4.36.0 和对应 Mathlib 的环境运行 `bash check.sh`，或从已有 Mathlib 项目用 `lake env bash 相对路径/check.sh`。脚本在临时目录依次严格编译并用 leanchecker 重放。已有[逐模块记录](logs/modules.log)汇总了各模块的检查输出，首模块复用已验收源码的本地重放记录。`sha256sum -c SHA256SUMS` 可核对文件。
