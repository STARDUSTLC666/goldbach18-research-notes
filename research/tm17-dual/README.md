# 17 态单行扫描可保留两个自由格

[Dual17 的 Lean 证明](src/DualLine.lean) 对 **J0 和 Q0 的任意填法**都成立。每格允许写 0 或 1、左移或右移、转到任一状态，也允许留空停机。共有 69² = 4,761 种组合。相比原 [Split17](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/2fb41354885a83b79d2ced46711599e83835f174/research/tm17-split)，多出一个可用于启动或换行的转移格。

单行扫描已经过核验。尚未构造能在空带上重复正确换行的控制，因此 [17 态空带搜索](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search) 仍未解决。

## 表及表示

以下按 A 至 Q 编号 0 至 16，每行依次是读 0 和读 1 的动作。完整定义见 [DualBase](src/DualBase.lean)。E1 缺失，两个问号位置可独立指定。

```text
1RK1RA_0LE0RB_1LB0RC_0RO1LP_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_???1RQ_1RD1RN_1RF0RL_0LG1RB_0RB0RN_0RJ1RM_0LD1LP_???1RC
```

记 [k] 为连续 k 个 1，状态字母读取紧接右边的格子。未画出的格子全为 0。

```text
pair' p q    11 0^(p−1) B0 [q+1]
signal p q   [p+1] 0 [q+1] 00 J0
```

两侧共用一套从 n−1 起向下试除的程序。与 Split17 相比，P0 改为 0LD，O0 改为 0RJ。空带边缘和中间分隔处的区别可以由原有的 D 状态判断。

* 左数为合数时，P 扫到左边缘。P0 后 D 读 0，接着走 D0、O0、J1、Q1。C 向右清除多余的 1，C0 使下一入口成为 (p−1,q+1)。
* 左素右合时，P 先扫到两块之间的 0。P0 后 D 读到左块最右的 1，D1 立即把控制交回 P。它扫过剩余 p 个 1，进入同一左边缘程序。该分支比原 Split17 少两步。
* 双素时，D0、O0 把读头送到 J0。与原 Split17 相比，成功信号晚一步。整个扫描此前从不读取 J0 或 Q0。两个自由格都能在成功后继续使用。

## 定理和验证范围

[DualTape](src/DualTape.lean) 的 `leftComposite`、`rightComposite`、`doublePrime` 都给出在整带上成立的确切时间等式。[DualFirst](src/DualFirst.lean) 证明到达自由格前的全部状态和纸带都与它们的填法无关。[DualLine](src/DualLine.lean) 的 `firstSlotIff` 和 `exhaustedIff` 对任意 p ≥ 1、q ≥ 2 给出两个结论。

1. 如果 p+q 有右项至少为 q 的两素数分解，机器在其中右项最小的分解处首次进入自由格，且进入的是 J0。
2. 如果没有这样的分解，机器在 E1 停机，全程不进入这两个自由格。

[DualRun](src/DualRun.lean) 的 `row98` 特化到 (89,9)。第一次使用自由格就是 (79,19) 的成功信号。Lean 给出时间 `lineTime 89 9`，Python 直接模拟得到 2,149,603 步。这里从指定数对出发，没有证明空带可达这个输入。

## 41 步空带启动及其局限

取 J0 = 1LK，Q0 = 1RA，从 K 开始。正式表 `start0` 用 [Start17](src/Start17.lean) 对调 A 和 K 的标签及全部跳转目标。初态 0 的表为

```text
1RD1RN_0LE0RB_1LB0RC_0RO1LP_0LG---_1LM0RF_1LG0LH_1LH1LI_0RK1RL_1LA1RQ_1RA1RK_1RF0RL_0LG1RB_0RB0RN_0RJ1RM_0LD1LP_1RK1RC
```

`boot` 证明它在 41 步进入 (4,2)。`halt` 证明在 237 步遇到未定义指令。`small` 通过 238 个经内核核验的素数分解，证明从 4 到 478 的每个偶数都有分解。因此 `refuted` 无条件排除这张表。其余填法不受这一反证影响。

另用 [audit.py](audit.py) 的绝对坐标模拟器，对所有 4,761 种填法从 (7,5) 的成功信号开始测试。20,000 步内，没有一种到达 (11,3) 的成功信号，1,669 种遇到停机指令，3,092 种在此窗口内没有判定。此项测试没有纸带宽度限制，使用的时间上限仅供筛选。该结果没有证明这些机器都不满足正式题面。

## 复验

Lean 4.36.0，Mathlib 修订 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。将已构建的 Mathlib 及其依赖的绝对库路径放入 LEAN_PATH 后，在本目录运行下列命令。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

脚本在新建的临时目录中逐个编译和重放 [14 个 Lean 模块](order.txt)。参阅[内核日志](logs/check.log)和[独立模拟日志](logs/audit.log)。试除原型由 skayla2007 与 OpenAI Codex 提交，来源及改动详见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
