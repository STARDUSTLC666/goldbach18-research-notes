# Recover17 的 1,173 种空带组合已全部判定

**固定其余 33 格，只改变 Q0 和初态，53 种组合停机，1,120 种永不停机。唯一的最晚停机发生在第 1,509 步。** 这是 [Lean 总定理 `wholeResult`](src/WheelResult.lean) 对任意运行时长的结论。组合按指令和起态计数，允许不同组合产生相同的轨迹。

最晚停机的组合取 Q0 为 `0RG`，原初态取 K。改名为初态 0 后，它在第 607 步进入 10 的标准入口，第 1,129 步报告 7+3，第 1,509 步在 E1 停机。见 [RecoverBoot](../tm17-recover/src/RecoverBoot.lean)。所有会停机的组合都违反题面步数条件。仅用[小区间证明](../tm17-fold/src/FoldInterval.lean)就能推出合规的停机至少需要 4,094 步。

**适用范围**　[`family`](src/WheelResult.lean) 证明，在该家族内存在满足[官网规约](../tm17-fold/src/Target17.lean)的机器，当且仅当强哥德巴赫猜想成立。因而这组表无法在假设有反例时提供合规的停机见证。没有排除其他转移表，尚未解决[官网题目](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)，也没有判定猜想。

## 为什么只需处理最小反例

令 `Pays M n` 表示机器 M 从初态 0、全零带出发，执行 t 步普通指令后停机，且 n ≤ 2t+4。停机格不计步。下列说法在 [FoldClock](src/FoldClock.lean) 中证明。

* `byLeast` 给出官网 Lean 命题的等价形式。**对每个可能的最小反例 n，存在一张 17 态表 M 满足 Pays M n。** 若有最小反例，就选该情形中的表。确定性保证停机时刻唯一。若没有反例，就选一张永不停机的表。这个证明用了经典逻辑。
* `split` 允许按任意性质分情况。`twoClasses` 特化到模 6 余 4 和其余两类偶数。不同情形可使用不同表，无须把识别余数的控制写进同一张表。此处只讨论题面中存在量词的逻辑含义。正式提交仍需满足[主办方关于完整转移表与署名的要求](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484)。
* `viaMark` 证明，若机器最终停机且曾在相对位置 i 留有 1，只要 n ≤ 2|i|+4，就能满足步数界。`signalCriterion` 用 Fold17 的二步循环信号代替最小反例这一前提。
* `maximum` 由表的有限性证明存在一个最大的有限停机步数 S，计时沿用本题约定。`exactBound` 说明官网命题等价于“若最小反例 n 存在，则 n ≤ 2S+4”。`cutoff` 给出同一命题的区间形式。没有计算 S，也没有证明这个关于最小反例的上界。

## 为什么可以每次加 6

[Stride17](src/Stride17.lean) 的 `atBad` 对 Recover17 的任意 Q0 和任意初态成立。若从空带到达反例 n 的标准入口，则机器一定在某个 t 停机，且有更强的 n ≤ t+2。入口带上相对位置 −(n−2) 的 1 保证了时间下界。试除失败导向 E1，标签交换把所选初态变成了 0。

对模 6 余 0、余 2 的两条数列，之前的逐行判定直接适用。`Lane` 只要求从空带进入本类的一个起点，以及在更早的各行均有分解时，从本类实际到达的成功出口回到加 6 的下一行。允许起点在 4 到 8,192 之间，允许行外的纸带内容发生变化。`covers` 证明这样就能处理本类的最小反例。`combine` 还需要一张能处理余 4 的表。**这两条数列的启动与回行条件、余 4 的停机表仍待构造。**

## 从 1,173 种减到 30 种

固定 [Recover17 的 33 格](../tm17-recover/src/RecoverCore.lean)。Q0 可以是 68 个普通动作之一，也可以留空。允许从 A 到 Q 任意初态启动，合计 69×17 种。通过 [Start17](../tm17-dual/src/Start17.lean) 交换标签，所有候选都成为初态 0 的机器。

1. [FourStarts](src/FourStarts.lean) 证明 11 个初态无论 Q0 如何填写都会永远向空白侧前进。I 从空带执行一步后等同于从 A 开始，D 同理等同于 O。时间界只给出最低步数，故可保留较晚停机的一方。Q0 留空时剩余初态最多走 5 步。由此只需考察 D、I、K、Q 与 68 个普通动作。
2. [Ray75](src/Ray75.lean) 在带段的一端保留任意未知尾串。逐步检查会拒绝越过边界读取尾串的动作。若正步数后回到相同的有限部分，即使尾串又多出一些符号，这段路径也能无限次重放。另一个检查器确认有限停机时刻，再用[小区间证明](../tm17-fold/src/FoldInterval.lean)排除所有少于 4,094 步的停机。
3. [Thirty](src/Thirty.lean) 的 `certificates` 逐一核对 272 个组合，`tally` 给出各类数量，`size` 确认剩余清单无重复。`thirty` 对任意实际反例 n 都证明，整个家族存在满足 `Pays M n` 的表，当且仅当下列 30 种里存在这样的表。

| 原初态 | 永不停机 | 过早停机 | 保留 |
|---|---:|---:|---:|
| D | 62 | 6 | 0 |
| I | 40 | 13 | 15 |
| K | 46 | 8 | 14 |
| Q | 66 | 1 | 1 |
| 合计 | 214 | 28 | 30 |

下列每行给出原初态和本轮保留的 Q0 动作。下一节单独处理这 30 种组合。

```text
I   0LB 0LG 0LK 0LL 0RB 0RE 0RF 0RM 0RN 1LG 1LJ 1LK 1LL 1LM 1RP
K       0LG 0LK 0LL 0RB 0RE 0RF 0RM 0RN 1LG 1LJ 1LK 1LL 1LM 1RP
Q           0LK
```

## 最后 30 种为什么不停机

[`wheel n l`](src/WheelBase.lean) 表示 Q 读取 0，右侧全空。左侧从读头向外依次是 1、0、n 个 1、0、任意有限尾串 l，尾串以外全空。每种表都从空带走到这种配置。每次返回时尾串不变，n 增加一个固定正数。

| Q0 动作 | 每轮增加 | 入口条件 | 已证转移 |
|---|---:|---|---|
| 0LB | 2 | n ≥ 2，偶数 | [WheelEven](src/WheelEven.lean) |
| 0LG、0LK、0RB、1LM | 3 | n ≥ 1 | [WheelThree](src/WheelThree.lean) |
| 0LL | 4 | n ≥ 1 | [WheelL](src/WheelL.lean) |
| 0RF | 4 | n ≥ 2，偶数 | [WheelEven](src/WheelEven.lean) |
| 0RE、0RM、0RN、1LG、1LJ、1LK、1RP | 4 | n ≥ 3，奇数 | [WheelGroup](src/WheelGroup.lean) |
| 1LL | 5 | n ≥ 1 | [WheelL](src/WheelL.lean) |

1. [WheelEnd](src/WheelEnd.lean) 证明最后两轮试除内的计数变化。七个奇数入口只需各自经过一小段固定动作便到达同样的计数状态。偶数入口的两种动作也共用该证明。
2. [WheelStarts](src/WheelStarts.lean) 从 30 种空带起点分别证明进入增长序列，并由归纳延伸到每一轮。[WheelGrow](src/WheelGrow.lean) 由左侧标记越来越远，证明全程不停机且任意两个不同时刻完整配置不同。
3. [WheelCount](src/WheelCount.lean) 把各分支恢复到全部初态。`correct` 对任意填法 q、初态 s 和步数 t 证明，`predict q s = some t` 当且仅当恰好在 t 步停机。`none` 对应永不停机。[WheelResult](src/WheelResult.lean) 检查枚举无重复、覆盖所有组合，并给出精确计数、最大值与唯一性。

## 离线查询

下载 [查询页](Recover17.html) 在浏览器打开。选择初态和 Q0 动作即可查询任意组合。即使禁用脚本，也能展开 53 种停机组合的完整清单。页面从已验证的证书读出时刻，可用 [atlas.py](atlas.py) 重建。

## 独立有限检查

[绝对坐标模拟](probe.cpp) 从每种空带起点运行至多 300,000 步，查找 4 至 8,192 的标准偶数行，允许行外的其他符号。53 个组合在时限内停机，只有 K 与 0RG 到达标准偶数行，在第 607 步进入 10，随后在第 1,509 步停机。该例另有 [Lean 精确轨迹](../tm17-recover/src/RecoverBoot.lean)。这项模拟没有排除更晚到达其他行的可能。另用 [Python 脚本](crosscheck.py) 逐项比较上述预测与模拟输出，[1,173 项全部一致](logs/crosscheck.log)。所有无限结论均在 Lean 中证明。

## 复验

保留同级的 `tm17-fold`、`tm17-recover`、`tm17-dual` 目录。使用 Lean 4.36.0 和修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 的 Mathlib，把编译好的库与依赖的绝对路径放入 `LEAN_PATH`。以下命令从当前目录运行。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -B generate.py | cmp - src/Thirty.lean
python3 -B starts.py | cmp - src/WheelStarts.lean
python3 -B crosscheck.py | diff -u logs/crosscheck.log -
python3 -B atlas.py | cmp - Recover17.html
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic probe.cpp -o "$tmp/probe"
"$tmp/probe" | diff -u logs/probe.log -
```

脚本在干净目录中编译并重放 [46 个模块](order.txt)。见[内核日志](logs/check.log)、[候选表生成记录](logs/cases.log)、[模拟结果](logs/probe.log)与[署名说明](NOTICE)。Python 用于寻找证书，证明由 Lean 独立核验。
