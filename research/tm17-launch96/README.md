# Solo17 · 单格改表的空带启动极限和单标记区间判据

[原表](table.txt) · [原理](Solo17.md) · [空带启动分类](src/SoloOptimal.lean) · [轨迹相遇判据](src/SoloInterval.lean) · [逐模块复核](logs/check.log)

这组定理研究 R95 的 Solo17。官网已验收的是 dukedomlyx 与 OpenAI Codex 的另一张表，见[正式验收提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/18907f35d5d7f9b31c3ae4941987166c03a012dc)。下列单格结论只约束 Solo17 的改法。

## 允许永久改动任意一格

保留原表至少 33 个动作。剩余一格可以任意选择写位、方向和目标态，也允许把该格改成未定义。允许任选 17 个起始状态，从全零带启动。状态编号 A=0，…，Q=16。第 n 行的标准入口 `row n` 为 (n−3,3)，比较的是状态和按读头相对坐标编号的整条纸带。

**68 步内进入第 6 行，恰有以下六种情况。** [allHits](src/SoloOptimal.lean) 给出双向分类。

| 唯一改动 | 空带初态 | 到达 (3,3) 的步数 | 后续情况 |
|---|---|---|---|
| H0 改成 `1LQ` | Q、O、J、D、P | 依次 32、33、34、35、36 | 永远到不了第 8 行或更高的标准入口 |
| H0 改成 `1RA` | Q | 68 | 第 188 步到 (5,3)，第 398 和 400 步配置相同 |

* [optimum、twoRows](src/SoloOptimal.lean) 因此给出两种启动要求下的最优时间。只要求到达第 6 行，最少 32 步。若随后还要到达任一更高的偶数行，最早到达第 6 行是第 68 步。若目标还包含第 10 行或更高的标准入口，第 6 行至少要到第 69 步才可能出现。未断言 69 步能做到。
* [SoloDrift](src/SoloDrift.lean) 证明第一种表从 Q 出发，354 步后每隔 265 步增加一个从左向右读作 `110` 的块。轨迹永不重复。用各块内的读位约束排除进入其他标准行。只验证轨迹无重复无法说明行覆盖。
* [SoloSecond](src/SoloSecond.lean) 证明第二种表在第 8 行报错，尽管有 8=5+3。第 188 步是整条轨迹进入第 8 行或更高标准入口的唯一时刻。
* [SoloEdit](src/SoloEdit.lean) 仅在原轨迹第一次读到某格时枚举该格的所有改法，此后每次遇到这格都按改表运行。[SoloBound](src/SoloBound.lean) 证明剪枝的可靠性，未定义动作单独处理。[A 组](src/SoloCertA.lean) 和 [B 组](src/SoloCertB.lean) 用内核求值检查 17 个起态。这里的 68 步限制只约束首次筛选窗口，后续轨迹结论有独立的无限时间证明。

## 原表只预写一个标记

从 D 出发，仅在坐标 −d 写一个 1，d ≥ 2。记其轨迹为 X(d)。[SoloPort](src/SoloPort.lean) 与 [SoloParity](src/SoloParity.lean) 证明

* d 为偶数时，时刻 d²+13d+47 的配置恰为第 d+4 行首。轨迹永不重复当且仅当从 d+4 开始的每个偶数都有素数分解。
* d 为奇数时，会不断扩大同一种中间配置。无论猜想真假，轨迹都不会重复。
* d、e 均为偶数且 2 ≤ d ≤ e 时，X(d) 与 X(e) 在各自某时到达同一配置，当且仅当区间 **[d+4,e+4)** 内每个偶数都有素数分解。相遇比较允许两个时刻不同。

特别地，对每个偶数 n ≥ 6，在左距 n−4 和 n−2 处各自开始一条单标记轨迹，两条轨迹相遇当且仅当 n 可以写成两素数之和。见 [interval、single](src/SoloInterval.lean)。若有失败，机器的两步循环保留失败行的长度。不同失败行的循环不相交，这就排除了意外提前相遇。

## 复核

使用 Lean 4.36.0 与相应 Mathlib，令 `LEAN_PATH` 包含依赖后执行

~~~bash
sha256sum -c SHA256SUMS
bash check.sh
python3 -B variants.py
python3 -B audit.py
~~~

[variants.py](variants.py) 独立复算 39,304 个有改动的空带起点和 17 个原表起点，并测试 50 个偶数距离，见[日志](logs/variants.log)。[原表复算](audit.py) 检查正常搜索。[来源与许可证](NOTICE)。
