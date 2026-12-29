# Solo17 与 Shift17 · 什么时候第一次重复

**[Solo17](solo.txt) 只需在 −2 写一个 1，从 D 态、原点出发，14 步到达 (2,2)，77 步到达 (3,3)。** [Shift17](shift.txt) 只在 −12、−11 有 1，从 O 态、原点起步，576 步到达 (7,3)。两张固定机表的所有 34 个动作均有定义。每行依次为读 0、读 1 的动作，A 至 Q 编号为 0 至 16。

两台机器都满足 **配置永不重复，当且仅当强哥德巴赫猜想成立**。对这两台机器，配置包括状态与按读头相对位置编号的整条纸带。本包进一步刻画了所有配置相同的时刻。证明不预设猜想成立，也不预设有反例。

[单标记判据](src/SoloSpec.lean) · [单标记下界](src/SoloMinimum.lean) · [Solo17 精确时间](src/SoloExact.lean) · [Shift17 精确时间](src/ShiftExact.lean) · [两机计时差](src/SoloTimer.lean)

## 可以直接计算的条件结论

4、6、8 都有素数分解。令 n=10+2k。若 n 是最小偶数反例，把各自的 `trigger k` 记为 T。T 是首次进入两步循环的时刻，**第一次看见重复配置是在第 T+2 步**。对任意 i<j，

$$
X_i=X_j \quad\Longleftrightarrow\quad i\ge T\ \text{且}\ j-i\ \text{为偶数}
$$

[Shift17](src/ShiftExact.lean) 和 [Solo17](src/SoloExact.lean) 的 `exactRepeat` 都把“存在这样的最小反例”写进右侧。`firstRepeat` 证明更早没有任何重复。`repeatBound` 给出已知重复时刻时最小反例的上界。

| 机器 | 固定的初始化 | 第 i 步和更晚一步配置相同时，最小反例 n 满足 |
|---|---|---|
| Shift17 | [两个相邻标记](src/ShiftSeed.lean) | n⁴+4n²+14944 ≤ 32i |
| Solo17 | [一个标记](src/SoloSeed.lean) | n⁴+4n²+14272 ≤ 32i |

两式还蕴含 n<i。这里的 i 是较早的时刻。只要存在反例，`trigger` 就能从它所在行的编号计算循环入口时间。对有分解的行，`trigger` 表示抵达本行获胜数对的时刻，不能据此断言发生循环。

### 计时方法

1. **选候选。** 对偶数 n 从 (n−3,3) 开始。右数为合数而左数为素数时左减二。左奇合数失败后会再遇到一个偶合数，两次左减一合计也减二。遇到双素数就直接换到 (n−1,3)，恰为 n+2 的行首。详见[单行覆盖](src/SoloRow.lean)和[升行操作](src/SoloPair.lean)。
2. **计每一步。** [ShiftTimer](src/ShiftTimer.lean) 的 `cut` 取有上限的试除所找到的最大因子减一，`winner` 找到首个可用左数或 1，`spent` 累加失败耗时。`start` 还包括之前各行耗时。试除时钟来自 [SplitTrial](src/SplitTrial.lean)。不需要逐格模拟至 T。
3. **排除提前重复。** 耗尽前最后一刻在 Shift17 是 Q，在 Solo17 是 E。之后只在 B 和 M 之间交替。若更早重复过，确定性会让这最后一个 Q 或 E 再出现，矛盾。见 [ShiftLast](src/ShiftLast.lean) 和 [SoloLast](src/SoloLast.lean)。
4. **推得四次界。** 对 2u+3 的试除时间至少为 (u+3)³，见 [ShiftCost](src/ShiftCost.lean)。每个较早的成功行至少收取首个奇候选的试除耗时，在无解行还要逐个收取所有奇候选。将两串立方和相加并计入启动步数，得到 [ShiftGrowth](src/ShiftGrowth.lean) 的界。Solo17 的界再使用下述时间差。

## 两份计时为何不同

在第 10 行，Shift17 和 Solo17 分别用 576、555 步到达 (7,3)。从这里起，左失败耗时相同，Solo17 每次右失败多走 4 步，每次成功升行多走 2 步。令 R 为此前所有行和本行已发生的右侧失败总次数。对 n=10+2k，两个 `trigger` 之间有精确关系

$$
T_{\rm Solo}+21=T_{\rm Shift}+2k+4R.
$$

公式由 [synchrony](src/SoloTimer.lean) 给出。下表只作有限核对。脚本独立逐格执行两台机器，再用算术递推核对从第 10 行至第 104 行入口各 126 个候选的到达时刻。

| 候选 | Shift17 | Solo17 | 差值 |
|---|---:|---:|---:|
| 7+3 | 576 | 555 | −21 |
| 89+9 | 11,473,284 | 11,473,351 | +67 |
| 83+15 | 12,533,080 | 12,533,151 | +71 |
| 79+19 | 13,111,560 | 13,111,635 | +75 |
| 101+3 | 14,999,946 | 15,000,027 | +81 |

## 为什么少不了那个 1

[noBlank](src/SoloMinimum.lean) 覆盖 Solo17 的 17 种初态、任意时刻、任意标准数对及任意有限尾带。从全零带开始，若处于 M 态，读头左边永远没有 1。证明先核对每种起点进入封闭情形的前缀，再对其后的每一步归纳。标准入口在 M 态左侧要求存在一个 1。结合 [77 步启动](src/SoloSeed.lean)，对这张固定表进入 (3,3) 而言，最少预写标记数恰为 1。

两表都不能直接用于[全零带真停机挑战](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)。上述下界只适用于 Solo17 的指定入口。其他空带构造如 [Fold17](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/c376e67c4ed160bb69740cba8a8c196d2d5918f1/research/tm17-absolute94) 已经能用循环报告反例。

## 复核

使用 Lean 4.36.0、对应 Mathlib 和 Python 3.9 以上版本。将依赖的绝对路径加入 `LEAN_PATH`，在本目录运行

~~~sh
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit_shift.py | diff -u logs/shift-audit.log -
python3 -B audit_solo.py | diff -u logs/solo-audit.log -
python3 -B timing.py | diff -u logs/timing.log -
python3 -B timing.py 98
~~~

[26 模块联合编译](logs/joint-build.log) · [Shift17 内核记录](logs/shift-check.log) · [Solo17 内核记录](logs/solo-check.log) · [新增 9 模块内核记录](logs/clock-check.log) · [算术交叉核对](logs/timing.log) · [来源一](NOTICE) · [来源二](NOTICE.solo)

脚本 [timing.py](timing.py) 可输入任意具体的偶数 n≥10，按顺序计算到这一行或更早的首个无解行。每行的输出依次为两张表的时刻、左数、右数与处理分支。脚本的有限执行与 Lean 对全部时刻的证明彼此独立。
