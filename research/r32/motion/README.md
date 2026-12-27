# R 起态机的全部原地周期与有界运动时间

分析对象由 [Base.lean](Base.lean) 的 36 个动作精确定义。每步必向左或向右走一格，双向二值纸带，指定空带从 R 出发。它与 [#9250 的精确停机表](../shift/README.md) 是两台不同的机器。

## 原地闭路

[AllCycles.classification](AllCycles.lean) 对任意初态、任意整带和任意正数 $p$ 成立。经过 $p$ 步后，状态、整带和绝对头位置同时复原，当且仅当 $p$ 为偶数且初始时已在以下两个构型之一。

* M 读 1，右邻是 0。
* F 读 0，左邻是 1。

所以最短原地正周期只能是 2。只比较相对于读头的纸带时，有限支撑情形还要处理全零带上单向平移的五个状态，见 [RelativeCycle](RelativeCycle.lean)。

从 R 空带起，记 $C_i$ 为时刻 $i$ 的状态和头相对整带，$H_t$ 为 O 态从当前格向右的三位依次为 1、1、0。[DirectTrigger.direct_return](DirectTrigger.lean) 对每一对 $i<j$ 证明

$$
C_i=C_j\quad\Longleftrightarrow\quad 2\mid(j-i)\ \land\ \exists t<i,\ H_t.
$$

**仍未证明所有 $H_t$ 都不出现。** 有关强哥德巴赫的等价关系见 [Tape.full_equivalence](Tape.lean)，其中 `FullNoRepeat` 比较状态和相对于头的整带。

## 任意宽度的统一步数界

定义

$$
B(m)=\big(\min\{(m+2)^4,16(m+2)^3\}+2\big)
      \big((m+2)^2(2m+7)+9m+1\big).
$$

[TimeSix.local_six](TimeSix.lean) 证明，对任意初态和任意双向整带，若时刻 $0,\dots,B(m)$ 的读头一直留在同一个含 $m$ 格的区间内，那么在时刻 $B(m)$ 已在上述二周期中。纸带在区间之外可以有无限多个 1。这个界是 $O(m^6)$，没有声称最优。

1. [TimeClip](TimeClip.lean) 只截取实际观察区间，证明在所考察前缀上保留状态、读位和位移。
2. [TimeTotal](TimeTotal.lean) 与 [ShortTotal](ShortTotal.lean) 分别给出 O 态访问次数的四次界和三次界。从时刻 1 开始，每两个相邻的 O 之间严格增加一个取值有限的整数。时刻 0 另计一次。见[四个比较量](Time.md)和[位置加权法](Short.md)。
3. [TimeInner](TimeInner.lean) 和 [TimeM](TimeM.lean) 处理 M 读 0 后的试除循环。至多 $m+(m+2)^2(2m+7)$ 步就会进入 D 或开始一直向左移动。在没有 O 的时段内，从 D 出发也只能左行。任何连续 $m$ 步都不可能在区间内一直单向移动。
4. 在尚未出现摆动且剩余时间足够时，排除 M0 与 F0 后，状态的等级位于 0 至 6，每 $m$ 步至少下降一次。[TimeNoO](TimeNoO.lean) 和 [TimeRoom.needs_visit](TimeRoom.lean) 由此给出每个完整时间段必有一次 O 访问。把段长和次数界相乘，就得到 $B(m)$。

[TimeSix.sparse_six](TimeSix.lean) 进一步给出一个待证明的目标。对任意无界自然数序列 $r_j$，空带永不重复等价于对每个 $j$，到第 $B(2r_j+1)$ 步为止至少有一次绝对头位置超出 $[-r_j,r_j]$。有限次越界不足以推出这一全称结论。

## 依赖与复验

[SixAudit](SixAudit.lean) 遍历证明项的常量依赖。`local_six`、`Short.visits_bound`、`blank_six`、`sparse_six` 均未命中列出的哥德巴赫定义、空带算术等价定理和反例日程表。用 `full_equivalence` 作阳性对照。详见[核查输出](dependencies.txt)。该检查的范围是源码列明的常量集合，证明项本身由 Lean 检查。

本目录保留完整模块导入链，其中早期时刻估计也导入了有限区间证书。重建见[复验说明](../README.md)。
