# Recover17 · 两类偶数的逐行判定和 98 的精确轨迹

这是一张 17 态二符号表，输入是指定的偶数行。**对每个不小于 4 且模 6 余 0 或 2 的偶数，机器必停机，其出口精确判定该数能否写成两个素数之和。** 对模 6 余 4 的偶数，机器也必停机，判定的附加条件如下。

这台机器使用预置输入。[官方空带搜索](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)要求从全零带自动运行、检查所有必要的行，并满足停机步数限制。这里的具体表从初态 0 的全零带只走四步就到 Q0，见 [blankEnds](src/RecoverSummary.lean)。此处没有解决空带搜索，也没有证明任一无限类的偶数均存在分解。

## 整行的精确判据

取偶数 n ≥ 4。状态 B 读到 0，读头相对位置 −(n−2)−1、−(n−2)、1、2 为 1，其他格为 0。停机格 Q0 和 E1 分别称为成功和失败出口。[RecoverDecision](src/RecoverDecision.lean) 的 `complete`、`unique`、`decideRow` 给出以下结论。

* 一定在有限步内到达两个出口之一，停机时刻和配置唯一。
* 到达 Q0 当且仅当存在有序素数对 (p,q)，满足 p+q=n，且 **q < 11 或 p+2 不是素数**。
* 到达 E1 当且仅当每个素数分解的两端都是至少为 11 的孪生素数对下端，即 p+2、q+2 也都是素数。没有任何素数分解时，这个全称条件自然成立。见 [failureMeaning](src/RecoverSummary.lean)。

后一条利用了两种排列。如果 p+2 不是素数，按 (p,q) 的顺序可得成功。如果 q+2 不是素数，交换两端即可。若有分解而机器到达 E1，那么每个分解的两个加数都必须模 6 余 5，因而 n 必须模 6 余 4。由此得到 [twoResidues](src/RecoverDecision.lean) 对其他两类偶数的无条件正确性。

## 表和运行规则

```text
1RK1RA_0LE0RB_0LJ1LC_0RO1LC_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ0LD_1RD1RN_1RF0RL_0LG1RB_0RB0RN_1RQ1RK_1LB0RP_---1RP
```

A 至 Q 编号 0 至 16。每行先读 0 后读 1，三个短横表示未定义。[RecoverCore](src/RecoverCore.lean) 的 `table q0` 将 Q0 留为参数。行内转移和成功出口到达的证书对 Q0 的全部 69 种填法都成立。上面的具体表 `rowTable` 在 Q0 停机。

用 (p,u,k) 表示入口。左边两格 1 位于 −p−1、−p。右边从 +1 起依次为 u 个 1、一个 0、k 个 1，代表 q = u+k。初始参数为 (n−2,2,0)。

1. K0 写 1，将完成试除后的两段连接。C 左扫后，J 区分外侧是空格还是另一条记录。p 合数时，回到 (p−1,u+1,k)。
2. p 为素数且 u ≥ 2 时，N 和 B 先后扫描右侧两段，完整试除 q。若 q 为素数，抵达 Q0。若 q 为合数且 p ≥ 4，回到 (p−2,1,q+1)，保持和不变，保留了继续检查所需的左项。因为 q+1 是大于 2 的偶数，此步跨过的位置不会给出分解。
3. 右侧第一段仅有一格时，即 u = 1，若 p 为合数，下一步正常下降并恢复 u ≥ 2。若 p 为素数且 p ≥ 4，则直接回退到 (p−2,1,q+1)，没有对 q 做完整试除。两个回退分支在 p = 3 时转入 E1。
4. [RecoverFront](src/RecoverFront.lean) 证明 u = 1 只能在 p+2 为素数且 q ≥ 11 时发生。因此若一行有满足成功判据的分解，则该行会在到达这个分解时或更早报告成功。[RecoverStop](src/RecoverStop.lean) 给出反方向的证明，利用前一格和前两格的素性条件，证明无满足判据的分解时会到达 E1。

精确步数公式见 [RecoverMove](src/RecoverMove.lean) 和 [RecoverExit](src/RecoverExit.lean)。时间均按普通转移计，未定义动作不计步。

## 两条轨迹

[RecoverRows](src/RecoverRows.lean) 和 [RecoverSummary](src/RecoverSummary.lean) 证明以下结果。时钟从每行的预置输入开始。

| 偶数 | 右侧合数回退位置 | 第一段仅一格时发生的情况 | 到达 Q0 的分解 | 转移次数 |
|---:|---|---|---|---:|
| 98 | (89,9)、(83,15) | 87 和 81 都是合数，均恢复正常扫描 | 79+19 | 3,404,972 |
| 148 | (139,9) | 137 是素数，略过了 137+11 | 131+17 | 12,198,544 |

148 是模 6 余 4 的具体例子。它说明漏掉一个真实分解后仍有可能在同行找到另一个。两个例子未用于推导无界判据。

## 另一种填法实现空带启动到 10

把 Q0 填为 `0RG`，从原 K 起步。交换 A 和 K 的编号后得到初态 0 的完整表。

```text
1RD1RN_0LE0RB_0LJ1LC_0RO1LC_0LG---_1LM0RF_1LG0LH_1LH1LI_0RK1RL_0RJ0LD_1RA1RK_1RF0RL_0LG1RB_0RB0RN_1RQ1RA_1LB0RP_0RG1RP
```

[RecoverBoot](src/RecoverBoot.lean) 的 `fromZero` 证明从全零带运行 607 步可到达第 10 行的标准入口 (8,2,0)，第 1,129 步到达 7+3 的 Q0。此时 Q0 已有动作，机器继续运行，到第 1,509 步就在 E1 停机。这个变体展示如何进入有效预置行，仍需解决成功出口的跨行控制。

## 重放

使用 Lean 4.36.0 和 Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。先将已构建的 Mathlib 及其依赖的绝对路径放入 `LEAN_PATH`。在本目录运行下列命令。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
bash check-boot.sh
python3 -B route.py | cmp - src/RecoverRows.lean
python3 -B audit.py | diff -u logs/audit.log -
```

脚本在临时目录编译并逐个重放 [14 个逐行模块](order.txt)。[启动脚本](check-boot.sh) 独立复验 9 个共享模块和一个启动模块，合计 15 个不同模块。[逐行日志](logs/check.log) 和[启动日志](logs/boot.log) 记录公理依赖。Python 生成两条路径的证明源码，另用绝对坐标逐指令复算全部 15,603,516 步，核对每个入口和停机配置，再单独核验启动变体的 1,509 步。[逐段记录](logs/audit.log) 供交叉检查，Lean 证明不以程序输出为前提。

试除核改编自 skayla2007 和 OpenAI Codex 的 Apache-2.0 构造。来源和改动见 [NOTICE](NOTICE) 与 [LICENSE](LICENSE)。

