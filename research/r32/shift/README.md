# 合并 E 与 N 的 18 态表及其可达关系

沿用 [Sesame7 的提前余数判定](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20769045)，首项合数、首素次合两类更新已由同一张表实现。**空带启动、单位精确停机和所有非双素数更新均成立。双素数更新全部失败，故仍未解决 #9250。** 具体地，机器在空带第 20 步到 $C(2,2)$，第 37 步到 $C(1,3)$，第 39 步停在 $H(4)$。这里使用 #9250 的精确停机语义。另一张以 R 为起态、没有显式停机格的表请看[运动分析](../motion/README.md)。

## 记号

以当前头位为坐标 0。$C(p,q)$ 的状态为 O，1 恰在 $[0,p]$ 和 $[p+2,p+q+2]$。$H(n)$ 的状态为 C，1 恰在 $-1$ 和 $[1,n]$。可达均指正步可达，允许经过其他数对。第 39 步到达终态，第 40 步无后继。

## 实表和结论

[JoinedMachine](JoinedMachine.lean) 中的 `SesameDown.Resume.Joined.machine v` 以 X 为 0，O 为数对入口，C 为停机状态。沿用 [Sesame7 的源文件](Sesame7EarlierResidue.lean) 中的状态字母。原先的 E 并入 N，原 A 改为编号 4。表中的 X1 取 1RD，上述定理允许这一格任意填写。若要求恰好一个停机格，就填非停机动作。

```text
编号   状态   读0   读1
 0     X     1LO   1RD
 1     B     0LM   0RB
 2     C     ---   1RD
 3     D     1RO   0RB
 4     A     1RA   1RK
 5     F     0RF   1LM
 6     G     0LG   1LH
 7     H     0LH   0LI
 8     I     0RA   1RL
 9     J     1RD   1RC
10     K     1RN   1RD
11     L     0RL   1RF
12     M     1LG   1RB
13     N     0RN   0RB
14     O     0LP   0RJ
15     P     1LQ   1LP
16     Q     1LA   0LR
17     R     0RO   1LR
```

| Lean 定理 | 核验内容 |
|---|---|
| `boot`、`blank_end` | 从全零带启动的上述三个时刻，第 40 步无定义 |
| `exact_unit`、`halt` | $C(1,q)$ 在第 2 步到达 $H(q+1)$，任意 $H(n)$ 都没有后继 |
| `ordinary`、`all_shift` | 对任意 $p,q≥2$ 正步到达 $C(p-1,q+1)$，包括非双素数情形 |
| `laws`、`no_merge` | 对所有 $p≥1,q≥2$，均不可能在任何正步到达 $C(p+q,2)$ |

## 回写如何统一

原核的首块出口是 D0 或 E1。试除命中合数时，纸带上从读头开始尚有 $j≥1$ 个连续的 1，左边有 $p-j≥2$ 个 1。[JoinResidue](JoinResidue.lean) 的 `erase_resume` 证明，令 E1 与 N1 同为 0RB，就能擦掉右余段并把下一轮试除的参数降到 $j-1$。原核的 `rounds` 保证下一个出口参数至多为 $j-1$。对 $j$ 作强归纳，所有长度至少 2 的首块最后都能到 D0。E0 与 N0 本来就相同，因此两个状态可以合并。启动用的 X 正是这样空出的状态。

D0 改写为 1RO。第一次经过它时在原分隔格写 1，进入右块开始同样的处理。第二次经过它时在原右端再添一个 1。以初始头位为原点，此时标记区为 $[1,p+1]$ 和 $[p+3,p+q+3]$，读头在 $p+q+4$ 的 O0。O0 向左，P1 扫过右块，P0 填上分隔格，Q1 擦去第 $p+1$ 格，R1 扫过剩余首块，R0 右移，头位恰为 1。相对新头位得到精确的 $C(p-1,q+1)$。末段共 $p+q+5$ 步，见 `restore`。

[AllExit](AllExit.lean) 和 [ShiftBoth](ShiftBoth.lean) 则在原先 E、N 分开的核上给出替代接法。E1 取 1RD 或 1LJ，J0 与 Q0 独立任意，所有普通更新与单位精确停机仍成立。此族的结论不包含空带启动。

## 可达关系的严格反证

[ShiftOrder](ShiftOrder.lean) 中的 `Downward.iff_pair` 适用于任意状态数。假设机器对所有 $p,q≥2$ 均可做普通更新，又满足单位精确停机和终态无后继。对 $p,r≥1$ 和 $q,s≥2$，有

$$
C(p,q)\text{ 正步可达 }C(r,s)
\iff p+q=r+s\ \land\ r<p.
$$

反复执行普通更新会到达 $H(p+q)$。任何可达的合法数对也要停在同一终值，因此总和相等。若目标首项更大，连续做普通更新就会回到原数对，产生与停机矛盾的正步回路。首项相等同样会产生回路。反向直接由普通更新迭代得出。这里没有首次返回或超时假设。双素数要求把总和增加 2，而本表的两条试除分支已汇合，正是失去这项能力的原因。

## 另一个方向及一般限制

[FastMerge](FastMerge.lean) 中的另一族 18 态表从空带第 16 步启动，满足全部双素数合并、单位两步和终态无后继。它们在所有允许的自由格选择下，都不能满足全部普通更新。[NoFastShift](NoFastShift.lean) 给出统一的 106 步轨迹及矛盾。两族的正面结论各自针对自己的转移表。

另有一个对状态数不限的检查方法。假设一张表满足 [SesameDown.Window.Laws](TerminalReach.lean) 中的双素数与普通更新、单位正步到达输出、输出无后继三条规则。若正步从 $C(p,q)$ 到 $C(r,s)$，其中 $p,r\ge1$，$q,s\ge2$，且步数小于 $p+q+r+s+5$，则必须同总和、$r<p$ 且 $(r,p]$ 中没有素数。于是首项为素数的普通移位至少需 $2(p+q)+5$ 步，合并到 $C(p+q,2)$ 至少需 $2(p+q)+8$ 步。证明见 [TailDistance](TailDistance.lean)。这组假设与上面的 `Downward` 不同，不能把这些下界直接当作失败候选表的性质。

## 复验与来源

执行 [复验脚本](../check.sh) 的 `shift` 模式。另用 `python3 check-joined.py` 独立核对空带、15 个单位输入和 144 组普通更新。模拟的有限样例不参与全称证明。

[Sesame7EarlierResidue.lean](Sesame7EarlierResidue.lean) 为 Sesame7 在 [#9250 原回复](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20769045) 分享的源文件，原样保留 Apache-2.0 署名。SHA-256 为 `4912b335ede0f1869b033f29161d43f32097053605f4b7fb17f24e099fd2cbc9`。该文件注明了对 STARDUSTLC666 的 [F12PairRules18](../../../lean/F12PairRules18.lean) 和上游 Cryptids 工作的沿用。新增证明见本目录其他文件。
