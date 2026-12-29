# Pulse 与 Spark17 · 从空带到搜索的外部干预

**第 11 步只改一次下一状态，就能从全零带接入 Relay17 的无界搜索。** 在这条包含外部干预的完整轨迹上，所有配置两两不同当且仅当强哥德巴赫猜想成立。若在第 t 步重复了较早的配置，存在满足 4≤n<t 的偶数反例。

[主定理 Pulse.oneRedirect](src/SparkSignal.lean) · [启动](src/SparkPulse.lean) · [原表](relay.txt) · [独立模拟](logs/audit.log) · [Lean 内核重放](logs/check.log)

**范围**　所有方案都用 17 个控制状态和两个带符号。外部决定何时改动，时刻没有编码在转移表中。各表的全部动作都有定义。仍缺少固定一张表的自主启动，以及用未定义动作报告反例。这没有解决[官网原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)，也没有证明强哥德巴赫猜想。

## 只改一次下一状态

使用 [Relay17](relay.txt)，从空带、状态 A、位置 0 开始。时刻 t 表示已经完成了 t 次转移。

| 时刻 | 实际动作及后果 |
|---|---|
| 0 至 9 | 每一步按 A0 的 1RA 写入 1、右移并保持 A |
| 10 | 外部将当次 A0 的下一状态改为 D。实际执行 1RD，写入符号与方向不变 |
| 11 | 恢复原表。D 读到 0，左边紧挨着 11 个 1。此刻完整配置与 R90 预写 +9、+10 两点的运行相同 |
| 15 | 进入 (9,1)。9 是合数，回退把左项减 2、右项加 2 |
| 399 | 进入 (7,3)，从第 10 行起用原表搜索 |

[Pulse.single 和 later](src/SparkPulse.lean) 证明第 11 步后每一个时刻的配置都与原两标记轨迹相同。这里的配置包括控制状态及相对读头的整条纸带。空带前缀的时刻也计入 [Pulse.bound](src/SparkSignal.lean) 的严格时间界。若两个时刻都不超过 10，左侧的 1 数不同。若早时刻不超过 10、晚时刻超过 10，假定晚时刻之前没有数论反例。此时原搜索仍会到达状态 P 的更大行。早时刻的配置若继续按原表运行，则永远是 A，故两者不能相同。两个时刻都在交接后时，应用原两标记的时间证明。

另一个方案只在启动表改一项。把 D0 从 0RQ 改成 1RD，由 D 空带执行 11 步，外部一次性恢复 0RQ。此后轨迹与上表逐时刻相同，见 [Pulse.eleven 和 also](src/SparkPulse.lean)。这一方案在交接前的状态一直是 D。完整轨迹的主定理针对前一个方案。

## 固定一张表可以从空带生成哪些入口

[Spark 表](spark.txt) 自己从 A 空带运行。它改了 Relay 试除器的两种内部符号，控制器 C、D、E、J、O、P、Q 保持不变。把下列配置记作 seed(p)。读头在第一段左侧的 0 上，外部全零。

```
   0  [P 0]  1^(p+1)  0  11  00
```

[Spark.generate](src/SparkRows.lean) 对所有自然数 k 给出到达 seed(8k) 和 seed(8k+5) 的精确时刻。只用这张固定表时，数对在这里是带形。它会继续按截短试除的结果生成新的带形。

| 步数 | 7 | 91 | 383 | 699 | 1535 | 2211 | 3847 | 5011 |
|---|---|---|---|---|---|---|---|---|
| p | 0 | 5 | 8 | 13 | 16 | 21 | 24 | 29 |

[SparkCore](src/SparkCore.lean) 证明从 seed(p) 用 3p+18 步可到 n=p+4 的截短试除入口，只试 2 和 1。若 p 是偶数，出口标记为 1，机器先生成一整段，再到 seed(p+5)。若 p 是奇数，出口标记为 0，直接到 seed(p+3)。这两个分支交替使 p 每轮增加 8。

[Spark.connect](src/SparkJoin.lean) 证明，对每个自然数 j，在 seed(24j+21) 仅由外部改用 Relay 表，读头与纸带都不动，就会进入 (24j+19,3)。左项 24j+21 可被 3 整除，保证了第一次回退。两表准确相差 15 项，包括 A、F、G、H、K、L、N 各自的两个动作及 M0。见 [Spark.changedSlots](src/SparkSignal.lean)。

j=0 时，在第 2211 步切换。独立模拟再用 3304 步到 (19,3)。[Spark.externalSwitch](src/SparkSearch.lean) 证明从切换起算的后续轨迹单射当且仅当强哥德巴赫猜想成立。若两个时刻 i<t 配置相同，就有偶数反例 n<t。这里 t 只计切换后经过的步数。证明用到切换后第 30 步的带宽上界，以及 97 以下偶数的有限检查。其他 j 的定理只保证进入相应行。

## 同步复现的精确上限是 43 步

[PulseTrace.exactPrefix](src/PulseTrace.lean) 对所有至多 17 态的固定二符号机成立。要求从全零带起步，每一步的写入位和移动方向与上面的外部干预轨迹相同。初态可以任取，无须事先指定新旧状态之间的对应关系。能同步复现的最长前缀恰为 **43 步**，即使要求有未定义动作，这个最大值仍然可取到。

1. [short](src/PulseTrace.lean) 是一张具体的 17 态表，Lean 直接核对了前 43 步。第 44 步两者都读 0、写 0，参考轨迹向左，示例表向右。
2. 若复现 44 步，则在执行动作之前的下列 18 个时刻，控制状态必须互异。时刻从 0 算起。

```text
0 1 2 3 4 5 6 7 8 9 10 11 26 12 41 25 40 42
```

每对时刻同步向后看，出现不同写入或方向时，两边从起点到当步的读入序列仍相同，而且比较全在 44 步之内。如果两处控制状态相等，确定性会逐步强制动作相同，产生矛盾。读入相同由空带和此前的写移一致性导出，见 align。独立的 [153 对复算](logs/trace.log) 也逐一检查了这个证书。

此方法受 [cyanseek 在讨论 #15484 的同步比较](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20860282) 启发。这里比较的是 Pulse 的空带轨迹。新的固定表若改变早期写移序列，或仅要求稍后达到同一带形，不受这个前缀界的限制。

## 固定修改一条转移无法到达标准入口

以原表 Relay17 为准，固定从 A 空带起步。允许永久修改至多一个表项，任选新动作或留空。[SparkStatic.lean](src/SparkStatic.lean) 的 TM17.Static.visits 证明，若到达 P，时刻只可能是 1、3、5、7，且 P 读到 0。若右边第一格为 1，则第二、第三格均为 0。noPair 排除了 P 正在第一块最后一个 1 上的入口。noFront 排除了 P 在第一块左边紧挨着的 0 上的入口。两项结论都允许任意块长和外部环境。

若不动 A0，机器一直向右写 1。若改 A0，逐一检查 68 个动作和一个缺省动作，包含原动作在内。checked 检查最多 12 步的前缀。raySound 证明头前方一直是空白的单向扫描不会访问 P。tailSound 处理这种扫描及四步返回的循环。证明覆盖任意时长。

只要求到达标准入口时，两项改动已经足够。把 A0 改成 1RO，D0 改成 1RA。仍从 A 空带启动，第 37 步到达 (2,2)，第 53 步到达 (1,4)。第 78 步起，P 在 9 个连续 1 的左边。每轮多写一个 1。块长为 k+9 时用 2k+25 步回到增长后的入口。见 firstEntry、following、growing。这张表没有保留哥德巴赫搜索。

## 复核

需要 Lean 4.36.0、相应 Mathlib 及 Python 3.9 或更高版本。将已构建的 Mathlib 依赖的绝对路径加入 LEAN_PATH 后，在本目录执行

```sh
sha256sum -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
python3 -B static_audit.py | diff -u logs/static_audit.log -
python3 -B trace_audit.py | diff -u logs/trace.log -
```

也可在 Mathlib 工作区运行 `lake env bash /绝对路径/check.sh`。脚本按 [order.txt](order.txt) 严格编译 30 个模块，每个模块单独执行 leanchecker。[audit.py](audit.py) 只按转移表逐格模拟，核对有限轨迹。无界结论见 Lean 源码。依赖、来源和改动见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
