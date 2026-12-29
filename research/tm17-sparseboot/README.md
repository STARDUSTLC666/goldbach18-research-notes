# Cascade17 启动标准候选恰需两个 1

沿用 [R80 的 Cascade17 表](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/e8e2369b22583f19d4e82506049cabea3d0dc0b1/research/tm17-cascade)，允许任选初态与初始读头位置。

* 初始纸带上若至多有一个 1，任意时刻都到不了标准候选。该结论也覆盖全零带。
* 初态 Q，头在 0，只有 −13 和 0 两格为 1。第 892 步到达第 10 行 (7,3)，接着在没有外部供给的情况下连续换行 44 次，到达第 98 行。

[sharp](src/SparseBoot.lean) 把这两个结论合在一起。这里的最小值只针对进入这张表的标准候选，度量的是 1 的个数。它不限制其他纸带编码或 17 态机器。**官网要求全零带启动。Cascade17 又无停机指令，且在首个右合数处持续右移。空带题仍未解决。**

## 两个 1 如何启动

A 至 Q 表示 0 至 16，每行先读 0、再读 1。下表与 [board](src/CascadeCore.lean) 一致。

```text
0RK0RA_0RB1LM_1LJ0LP_0RE1RQ_0RE0LC_0LM0RF_1LG0LH_1LI1LH_0RL1RA_0LJ1RI_0RD1RN_1RF1RL_0LG1RB_0RB0RN_1RP1LE_1LO0LB_0RL1RO
```

用 [k] 表示连续 k 个 0，状态字母放在读头前。候选 (p,q) 的标准图样为 `1 0 1 [p−1] B1 [q+1] 11`，第 n 行从 (n−3,3) 开始。

把两个 1 放在 −(n+3) 与 0，Q 从 0 出发。前六步为 Q1、O0、P0、O1、E1、C0，生成右端的双标记并把原标记左移一格。J 向左找到另一个 1，恢复试除位置。总计 2n+11 步后到达 (n,0)。这里 q=0 只是中间图样。对偶数 n≥6，首先试除偶合数 n。若 n−1 也为合数，随后试除 n−1 与 n−2，再到 (n−3,3)。后续行的标记均由机器自己写入。

[boot、family](src/SparseBoot.lean) 证明上述条件足够，尤其适用于全部 n=6k+10。若 D(p) 是 [downTime](src/CascadeDown.lean) 定义的左合数下降耗时，启动总时间为

```text
2n + 11 + D(n) + D(n−1) + D(n−2)
```

若 n−1 为素数，机器尝试右项 1。[earlyExit](src/SparseBoot.lean) 证明经过第一个下降、左素数测试和额外 15 步后，B 进入右侧全零区并向右持续移动。这个例外覆盖 n=6、8。

[seededRows](src/SparseBoot.lean) 把一般启动和 [rows](src/CascadeRows.lean) 的任意次换行连接起来。仍需每一行首个被选择的左素数 p 使右项 n−p 也为素数。[firstExit](src/SparseBoot.lean) 给出 n=10 的例子。第 98 行首个被选中的是 (89,9)，右项为合数，程序没有转试有效分解 98=79+19。右合数标记之后再走 525 步即进入 E 的右移区。以下累计时刻由 [独立坐标模拟](audit.py) 有限复核。

| 事件 | 累计步数 |
|---|---:|
| 进入 (10,0) | 31 |
| 进入 (7,3) | 892 |
| 进入第 98 行 (95,3) | 10,002,062 |
| 开始试 (89,9) | 11,321,232 |
| 得到 9 的合数标记 | 11,728,305 |
| 进入 E 右移区 | 11,728,830 |

## 单个 1 为什么不够

[SparseCert](src/SparseCert.lean) 让两个有限自动机分别从远处向读头读入左右半带。左侧有 4 个状态，右侧有 9 个状态，初态都是 0。前置任意多个远端空白不会改变初态。对机器状态和当前格的 34 种组合，各有一个 36 位掩码。第 9l+r 位允许左右状态 (l,r)。总共 1,224 个抽象配置，其中 565 个被保留。

向右移动时，把右半带拆成下一格 d 和余下半带 r。旧右状态为 east(d,r)，新右状态为 r。若写 w，新左状态为 west(w,l)。向左对称。Lean 在有限状态上穷举检查这些蕴含式，再用步数归纳证明对任意长的运行均有效。初始任意单标记配置都被覆盖。机器在 B 或 D 读到 1 时，允许的右状态只有 0 和 2，右半带至多剩一个 1。标准候选要求右侧有两个 1，因此不可能到达，哪怕候选两侧还附有任意有限串。详见 [oneRight、noPair](src/SparseBound.lean)。

## 用于筛选变体

[noPairFor](src/SparseBound.lean) 适用于任何通过同一闭包检查的 17 态部分转移表。停机指令不产生后继，自动符合检查。[noPatch](src/SparseBound.lean) 进一步证明，任意重写 Q1 并任选其他指令改为停机，单标记仍无法启动标准候选。

[screen.py](screen.py) 从初始配置重建掩码，逐位比对 Lean 源码，再列出每个槽位允许的非停机指令。对给定的表，传入完整的下划线分隔字符串作为唯一参数即可检查。返回 Fits 时适用上述定理。未通过只说明该证书无法排除它。

按 [有限枚举记录](logs/screen.log) 保持其他格与 Cascade17 一致，仅改 C0、C1、E1、O0、O1、P0、P1、Q1 时，符合检查的全定义表共有 223,493,379,120 张，若允许停机则总计 320,076,979,200 张。各格可独立选择，表按固定状态编号计数。这些数量来自脚本。Lean 的全称证明直接使用闭包条件，不依赖枚举计数或模拟结果。

## 复核

使用 Lean 4.36.0、Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`、Python 3.10 或更新版。先在已构建好的同版 Mathlib 工程中执行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"`，确保依赖为绝对路径，再进入本目录。

```sh
set -euo pipefail
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
python3 -B screen.py | diff -u logs/screen.log -
```

[check.sh](check.sh) 在临时目录逐个严格编译 15 个模块并用 leanchecker 重放。全部模块见 [order.txt](order.txt)，复核记录见 [logs/check.log](logs/check.log)。来源与许可见 [NOTICE](NOTICE) 与 [LICENSE](LICENSE)。
