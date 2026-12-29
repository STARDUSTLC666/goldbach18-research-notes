# R87 · 固定 Next17 的标记半径和最短准备时间

**从全零带先用任意有限状态的二符号机器写带，再切换到 [R85 原表](table.txt) 的任一起态，最少需要 5 步准备。若要求交接时所有 1 都在半径 3 内，最少需要 9 步。** 两个界都能达到。这里按写入并左右移动一格计一步，切表时不移动读头。

这是对指定控制器的研究。[官网 17 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)要求全程使用一张表。外部换表尚未消除，R85 的穷尽结果依然是二步循环，真停尚未实现。

## 何谓启动成功

采用 [CrossOD.Enters](src/CrossOD.lean) 的定义。交接后存在某个时刻，完整配置等于 `view (point p q [] [])`，其中 p ≥ 2、q ≥ 3、p+q 偶。标准配置为 M 态，读头在方括号内，其余未示出位置为零。

```text
… 0 0 1 0 1^(p−2) [1] 0 1^(q+1) 0 0 …
```

下界允许到达任一标准候选，包含行内候选，时间不限。上界的两个准备方案都到达第 6 行的 (3,3)。

* [PocketPrefix](src/PocketPrefix.lean) 的 `prefixLowerAny` 和 `prefixSharp` 给出 5 步界。朝右连续写 11010，切换到 D 态。此时头左侧 −5、−4、−2 三处为 1，原表再走 80 步即到。若准备最多 4 步且全程朝同一方向，交接时只有一侧的 4 格可能带标记。[PocketWing](src/PocketWing.lean) 排除了两侧共 544 种单侧输入。若两个方向都走过，则标记限于半径 3，且不可能同时标记 −3、+3。
* [PocketDistance](src/PocketDistance.lean) 的 `distance` 证明任意两个带标记的相对位置 i、j 都要求准备时间至少 |j−i| + min(|i|,|j|)。半径 3 内能成功的输入必须同时标记两个端点，所以至少 9 步。`shortRadiusSharp` 中朝右写 110001，再朝左写 110，切换到 A 态，原表再走 42 步即到。
* 5 和 9 都衡量切表前的准备时间。它们不对首次到达候选的总时间给出最优性断言。

## 不同标记数所需的最小半径

以交接时读头位置为 0。允许任选 17 个起态，A 为 0，D 为 3。表中各例的步数从交接开始。

| 允许的标记数量 | 最小半径 | 起态与坐标 | 步数 | 到达候选 |
| --- | ---: | --- | ---: | --- |
| 恰 1 个，沿用 R86 | 26 | D，−26 | 20623 | (23,3) |
| 恰 2 个 | 7 | D，−7、−4 | 212 | (5,3) |
| 恰 3 个 | 4 | D，−4、−2、4 | 47 | (3,3) |
| 恰 4 个或不限数量 | 3 | A，−3、−2、2、3 | 42 | (3,3) |

单标记见 [CrossMin.globalSharp](src/CrossMin.lean)。其他下界及达到界的实例见 [PocketSharp](src/PocketSharp.lean) 和 [PocketMarks](src/PocketMarks.lean)。双标记下界覆盖半径 6 内 17 × 78 种无序双标记。半径 3 内穷尽全部 17 × 128 种起态和纸带，恰有 25 种成功。每一种都需要两个端点和总共至少四个 1，且在 116 步以内到达 (3,3)。

下表列出全部成功配置，编号为各个 1 对应的 2^(i+3) 之和，i 是它相对读头的坐标。其余起态都不行。

| 起态 | 纸带编号 |
| --- | --- |
| A | 75、83、85、99、101、107 |
| C | 99、115 |
| H | 85、91、101、107、109、125 |
| I | 93、107、109、123 |
| K | 75 |
| L | 101、117 |
| O | 107、123 |
| Q | 99、115 |

## 如何排除任意时刻的到达

[CrossSignal](src/CrossSignal.lean) 与 [CrossOD](src/CrossOD.lean) 证明，进入标准候选后，无论等多久，未来总会遇到 D 读 1 或某个偶数行的穷尽配置。证明同时覆盖成功复位和穷尽循环，不预设强哥德巴赫猜想。

[PocketTest](src/PocketTest.lean) 记录有限证书。[PocketCheck](src/PocketCheck.lean) 逐项用 Lean 内核检查。[PocketVerify](src/PocketVerify.lean) 的 `result` 将证书提升为可达性充要条件。失败证书包括单方向永续运行、短周期及持续增长的轨道。最后一类由 [PocketWide](src/PocketWide.lean) 推广了 R86 的 q=2 增长引理，允许左端携带任意有限额外内容。这些轨道最终永远避开上述必要事件，所以无论过去和未来都不能到达标准候选。

## 复核方法

使用 Lean 4.36.0 和对应 Mathlib，将 LEAN_PATH 设为依赖的绝对路径后执行

```sh
sha256sum -c SHA256SUMS
bash check.sh
python3 audit.py
```

[新模块日志](logs/new.log) 汇总 9 个新模块分别严格编译及 leanchecker 重放的结果。其余 17 个模块的源码沿用既有版本，记录分别见 [R85](logs/base.log) 和 [R86](logs/prior.log)。check.sh 在临时目录内从头复核全部 26 个模块。PocketCheck 内核计算较重，本次重放峰值约 8 GiB。

[独立模拟](audit.py) 直接使用绝对坐标复核实例，并对多个输入族作有限步交叉检查，见[模拟日志](logs/audit.log)。其中五步准备后仅见一种成功纸带的观察只及切表后 300 步，不声称已证明唯一性。授权及来源见 [NOTICE](NOTICE)。
