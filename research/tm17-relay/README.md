# Relay17 可在预置行之间复位，并在首个失败处停机

**同一张 17 态二符号表，用 Q 读 1 作为唯一停机指令。** 对任意 n ≥ 4 和任意有限 k，机器从规定的有限纸带开始，依次检查 n、n+2、…、n+2k。若遇到无两素数分解的一行，它就在该行停机。若全部通过，它向右持续移动。Lean 还证明，换成一张固定、可计算的无限纸带，从 4 开始检查全部偶数，机器永远有下一步当且仅当强哥德巴赫猜想成立。

**[17 态空带搜索题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍未解决。** 每行的长度已编码在初始纸带上。机器负责试除、下降、成功复位和失败停机。尚缺从空带启动以及在运行中生成下一行长度的机制。无限纸带含有无穷多个 1。本包没有断言这台机器在该输入上一定不停机。

[状态 0 版本与停机时间上界](TARGET.md) 给出了归一化转移表和逐项对照题面的 Lean 定理。下文沿用原表编号。

## 表与入口

A 至 Q 分别编号 0 至 16，每行先列读 0、后列读 1。未定义指令记为 `---`。下列标签与 [RelayCore.lean](src/RelayCore.lean) 中的 `table none` 一致。

```text
0RK0RA_0RB1LM_1LJ1LP_0RE1RI_0RE1RO_0LM0RF_1LG0LH_1LI1LH_0RL1RA_0LJ1RQ_0RD1RN_1RF1RL_0LG1RB_0RB0RN_0RE1LC_0LP0LC_0RL---
```

用 [a] 代表连续 a 个 0，B 放在读头所读的 1 前方。首行以 p=n−2、q=2 启动。未注明的纸带位置均为 0。

| 用途 | 初始纸带 | 停机条件 |
|---|---|---|
| 单行失败停机 | `10101 [p−1] B1 [q+1] 11` | n 没有两素数分解 |
| 单行成功停机 | `101 [p−1] B1 [q+1] 11 000101011` | n 有两素数分解 |
| 多行搜索 | 第一种输入右端依次接上各行的 `load` | 至少有一行失败 |

要接入总和为 m 的下一行，在当前末尾两个 1 后面添加长度 m+11 的数据块。

```text
load(m) = 000101 [m] 10011
```

## 控制与复位

[RelayCore](src/RelayCore.lean) 把试除计数器改成以 0 分隔的两串 1。遇到左项为素数，D1 进入 I，利用 I0、L0、F0、M1 启动右项试除。回到左端时，J1 进入 Q，Q0 与 I0 执行相同动作。Q1 因而可以独立留作停机。左右合数两条路径都经 E 和 O 扫到末尾的 11，再由 C、P 和 J 把中间标记左移一个位置。

- 若 p ≥ 3 且两项没有同时通过，降至 (p−1,q+1)。若 p=2 且 q 是合数，左端回扫进入额外标记并触发 Q1。[RelayGuard](src/RelayGuard.lean) 与 [RelayRow](src/RelayRow.lean) 对任意右侧续串证明这些路径。成功时选中右项最小的分解。
- 双素数在右端第一个 1 进入 D。若右侧有 `load(m)`，从这里到新输入 (m−2,2) 恰用 **3m+19** 步。已用纸带留在左方，后续数据不变。取 m=p+q+2 得到 (p+q,2)。精确转移见 [RelayReset](src/RelayReset.lean) 的 `nextRow` 和 `transfer`。
- [RelayBatch](src/RelayBatch.lean) 的 `positiveIff`、`negativeIff` 证明两种单行用法。`blockIff` 给出任意有限长度的搜索等价式。`unsafeBlock` 更进一步证明，一旦规定的有限前缀中有失败行，此后的任意有限续串都不改变停机时刻。

## 一张可直接按坐标计算的无限纸带

令初态为 B，头位为 0。坐标 x ≤ 5 时，仅在 −6、−4、−2、0、4、5 写 1。坐标 x ≥ 6 时，当且仅当下列五个数中至少有一个是完全平方数时写 1。

```text
x+53, x+55, x+59, x+60, x+63
```

[RelaySquares](src/RelaySquares.lean) 的 `squareTail` 证明了上述右尾公式。该输入只用平方数编码行边界，不含任何素性结果。右端双标记第 j 次出现的起点为 j²+16j+4，j 从 0 开始。

[RelayInfinite](src/RelayInfinite.lean) 用有限前缀定义这张纸带的每一位。`locality` 证明时刻 t 之前的停机行为不受坐标大于 t 的纸带影响。有反例时，有限前缀的统一停机时刻可转移到无限输入。所有偶数均有分解时，每个给定时刻都可以选足够长的有限前缀来证明有下一步。两方向分别得到以下等价式。

- `streamIff` 给出 `Halts stream ↔ ∃ j : ℕ, ¬Has (4+2*j)`。
- `evenIff` 给出 `Live stream ↔ ∀ n : ℕ, 4≤n → Even n → Has n`。
- `unboundedSupport` 证明每个坐标界右边仍有 1。这项条件使无限输入与空带问题之间的差距可以明确核对。

## 独立复核

Lean 4.36.0，Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。把已构建的 Mathlib 和依赖绝对路径加入 `LEAN_PATH` 后，在此目录执行以下命令。脚本使用临时目录和单线程编译，逐模块运行内核重放，公理列表见[记录](logs/check.log)。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

[audit.py](audit.py) 独立按绝对坐标执行普通转移，检查 4 至 32 全部单行的两种停机条件、跨行复位和平方数位置。下表为[有限运行记录](logs/audit.log)中的示例，具体步数未作为全称证明的前提。

| 预置序列 | 普通转移结果 |
|---|---|
| 4、6、8、10、12、14 | 全部成功，第 4,090 步进入向右漂移 |
| 5、7、9、11、13 | 在 11 所在行第 2,666 步触发 Q1，未进入 13 |
| 98、100 | 98 取 79+19，100 取 97+3，第 4,318,260 步进入向右漂移 |
| 148 | 取 137+11，第 8,841,241 步进入向右漂移 |

试除核改编自 skayla2007 与 OpenAI Codex 的 Apache-2.0 构造。来源、改动和署名见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
