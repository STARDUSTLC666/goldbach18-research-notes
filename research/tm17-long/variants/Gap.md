# Gap17 让右数的两段共同参与试除

[完整表](../src/GapBase.lean) 的 J0 可选。以下表格把 J0 固定为 `0LO`，对应 [GapReset](../src/GapReset.lean) 的 `program`。动作按 A 到 Q、先读 0 再读 1 排列。

```text
1RK1RA_0LE0RB_0RJ1LC_0LQ1RD_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0LO1RK_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LO0LP_0LC1LP_1RC1RO
```

把标准数对右侧的 q 个 1 改为 `1^u 0 1^k`，其中 u ≥ 2、k ≥ 0，q = u+k。令 T 为试除时钟，a 为被测数的最大真因子减 1。

* [GapEntry](../src/GapEntry.lean) 的 `rightEntry` 证明左项 p 为素数时，经 T(p)+q+4 步进入 q 的完整试除。N 扫完首段，N0 跨过分隔零，B 扫完末段。两段长度无需事先固定。
* [GapDown](../src/GapDown.lean) 的 `leftFail` 证明左项是合数时，经 T(p)+2p+a+5 步得到 (p−1,u+1,k)，右侧的分隔得到保留。这两项结果都不依赖 J0。
* 固定 J0 后，双素数常规入口 (p,q) 合并成 (s+1,1)，其中 s=p+q。若 s+1 是合数，会转入 (s,2)。若它是素数，右项为 1 的特殊路径会使左项加 2。[GapSkip](../src/GapSkip.lean) 的 `nextRow` 证明最终达到 (s+2z,2)，0 ≤ z ≤ 2。因为 s ≥ 4 时，s+1、s+3、s+5 至少有一个是大于 3 的 3 的倍数。
* 若 z=2，第二个跳过的偶数已有分解 s+4=(s+1)+3。若 min(p,q) ≤ 5，`smallWitness` 也给出所需的首个分解。其他情形依然缺少统一证明，不能普遍放行这种跨行操作。

[GapOrbit](../src/GapOrbit.lean) 的 `push` 精确给出右拒绝后的状态。原左项保留在左边，新局部任务改成 (q−1,1)，未实现本行应有的回退。[GapLive](../src/GapLive.lean) 的 `allPairs` 证明对每个 p ≥ 2、q ≥ 1 的常规输入，任意时刻都有运行配置。`blankPath` 给出 A 空带 12 步后的左漂移，`blankNeverRepeats` 证明任意两个不同时刻的相对配置不同。这说明该表没有实现预想的空带启动。要由其永不停机推出本题等价，仍须独立证明不存在反例。

在上一级目录运行 `bash check-variants.sh` 可编译并重放各定理。构造来源与改动见 [NOTICE](../NOTICE)。
