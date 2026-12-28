# R56 七状态读入器的精确时钟

本目录沿用 `Goldbach18.Port56`、`board f` 与 `Routed f`，以 F（5）空带启动，O（14）为数对入口，R（17）为停机输出。以下记数对配置为 C(p,q)，记输出为 H(n)。结论仅覆盖这族接线，未假设读入器可以识别全部素数，也未构造 #9250 完整解。

## 单轮与累积耗时

`CostReader56` 从任意 `h : Routed f` 构造 `h.clock`。G、H、I、K、L、M、N 七行读 1 时保留该位，右移并进入这七个状态之一，读 0 时通过用 0RO，拒绝用 0LC 或 0LP。令 `c := h.clock`。从 G 开始走 x−2 次后所在状态的接受位定义了 `c.passes x`。给定其他满足同一接口的读入器，`Clock.identified` 证明其 next、take 与直接解码一致。

对 p,q ≥ 2，`CostStep56` 给出真实纸带的逐步路径，`CostUnique56` 证明下列给定条件下到达目标的时刻唯一。

| 条件 | 从 C(p,q) 到达 | 步数 | 定理 |
|---|---|---|---|
| p、q 均通过 | C(p+q,2) | 4(p+q)+20 | `Clock.merge_iff` |
| p 拒绝 | C(p−1,q+1) | 4p+10 | `Clock.first_iff` |
| p 通过、q 拒绝 | C(p−1,q+1) | 4p+2q+14 | `Clock.second_iff` |

`Progress.unique` 更一般。只要每个合法非单位数对都能合并或普通更新，从 p≥1、q≥2 的数对出发，任一有定义配置至多出现一次。重复会导致周期，既不能在稍后停机，也无法在有限周期中到达任意大总量。后者由每步最多扩大一格的界排除，无需假设运行最终停止。

`CostChain56` 给出连续 k 次普通更新的总成本。若 k<p 且每个 i<k 时 p−i、q+i 未同时通过，则到达 C(p−k,q+k) 恰用

```
2k(2p−k+6) + ∑_{0≤i<k 且 p−i 通过} (2(q+i)+4)。
```

若此时首次双通过，再加 4(p+q)+20 步至 C(p+q,2)。若 k=p−1 跑完仍未双通过，再加 6 步至 H(p+q)。相应定理为 `Clock.chain_iff`、`hit_iff`、`stop_iff` 及合并两种情况的 `exit`。

## 启动及跨表转移

* `CostSeed56` 与 `CostHalt56` 给出 `Routed.start_iff`。从空带到 C(2,2) 当且仅当 G0=0RO 且 t=32。若第一个通过的偶数为 2r+2，`Clock.blank_choice` 证明 r<7，并在 2r²+24r+32 步到达 C(2r+2,2)。若无偶数通过，则空带轨迹永远有定义。
* `Routed.same_time` 证明任意两张 Routed 表，只要在 2 到 n−2 的闭区间上接受答案逐项相同，从空带到 H(n) 在每个给定时刻 t 同真同假。无需另假定接受 2。证明把初始试探及每轮数对的两段路径按步数对齐，允许中间状态不同。
* 如已提供两张表的同一 `Test` 规格并且它接受 2，可直接调用 `CostTransfer56` 的 `Routed.copy_terminal`。不同规格可用 `Routed.timed`，数对起点可用 `Clock.transfer`。

## 复验

依赖 R56 的 Route56 及传递导入。见[总复验脚本](check.sh)和[逐模块公理记录](logs/compile.log)。光锥论证沿用本工程 Enumerate49 的思路，许可见 [Apache 2.0](LICENSE)。
