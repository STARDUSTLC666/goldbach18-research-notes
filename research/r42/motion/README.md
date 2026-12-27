# 原机能否从空带进入二周期

**仍未判定。** 这里研究指定的 R 起态、全零纸带 18 态机。它与 #9250 要求在单位输入输出后停机的构造问题不同。

* [四次读数](signal.md)证明重复完整构型当且仅当某时刻及随后第 1、3、6 步的控制依次为 Q、D、Q、O。若这些读数出现，则首次进入物理二周期在最后一次读数后 14 步。见 [ForkWatch41](ForkWatch41.lean)。
* [P 态平衡](balance.md)证明，若全带仅有一个连续的 1 段，读头在其中且左臂至少两格，则要求右臂不长于左臂。这个全程条件恰好等价于无重复。见 [CoupleLaw41](CoupleLaw41.lean)。
* [局部检查成本](observations.md)刻画直接排除触发字所需的取样数，并对允许辅助证书的检查点归纳给出限制。见 [SignalGuard42](SignalGuard42.lean) 和 [SignalGap42](SignalGap42.lean)。
* [Presburger 障碍](presburger.md)证明某类逐步闭合的不变量在 P 态截面不能由有限组加法算术公式覆盖，即使逐层任意选取公式。结论的量词和适用范围见 [Middle42](Middle42.lean)。

[新增 43 个模块](new.txt) · [编译、公理及依赖审计、内核重放](audit.txt) · [含历史依赖的构建说明](../README.md)
