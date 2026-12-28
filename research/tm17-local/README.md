# 一张左项未过筛时只读右段首格的 17 态表

这张表把左项未过筛时的移位耗时降到 **2p+6 步**，与右项长度无关。它满足空带启动、单位停机和全部双素数合并，但仍会误收合数 25。**完整的 [17 态行为挑战](https://www.goldbach.tech/?lang=zh#status?q=L-goldbach-tm-goldbach17-behavior-challenge) 仍未解决。**

## 表与逐步结论

行从 A 到 Q，每行先读 0 后读 1。A 是空带初态，D 是数对入口，C 是停机态。构造时的 A 和 D 已互换。令 C(p,q) 表示 D 从第一段首格读起的配置，两段分别有 p+1 和 q+1 个 1，中间隔一格 0。H(n) 为停机态，非零格相对位置是 −1 和 1 至 n。

```text
A 1RD 1RE    B 1LI 1RC    C --- 1RA    D 0RB 0RB
E 1RD 1RF    F 0RG 1RJ    G 0LL 1LH    H 1LL 0LE
I 1LH 1LI    J 1RD 1RN    K 0RD 1LK    L 0LI 0LM
M 1LK 1LM    N 0RG 1RO    O 1RD 1RP    P 0RG 1RQ
Q 0RG 1RF
```

[Local70](src/Local70.lean) 证明空带 23 步到 C(2,2)，任意 C(1,q) 两步到 H(q+1)，且 H(n) 没有后继。令 S=p+q，筛选条件为 n=2、n=3 或 n 除以 6 余 1、5。对任意 p,q≥2，[LocalMoves70](src/LocalMoves70.lean) 在整数纸带上证明下表。步数为确定到达时刻，未对一般输入声称首次到达。

| 条件 | 所到配置 | 步数 | Lean 定理 |
|---|---|---:|---|
| 左项未通过 | C(p−1,q+1) | 2p+6 | `leftDrop` |
| 仅左项通过 | C(p−1,q+1) | 2S+14 | `rightDrop` |
| 两项均通过 | C(S,2) | 2S+15 | `promote` |

[LocalWrite70](src/LocalWrite70.lean) 的 `localShift` 更强。约定读头起点为 0，位置 −1 是 0，位置 0 至 p 是 1，位置 p+1 是 0，位置 p+2 是 1。两侧外接任意有限布尔串。左项未通过时，机器用 p+2 步走到 G，仅读到右段首格。再用 p+4 步回到原位，入口仍是 D，位置 p 变为 0，位置 p+1 变为 1，其余内容全保留。右项未通过时先恢复同一 G 配置，随后共用这一段回写。详见[手工轨迹](Local17.md)。

## 有效范围与反例

`allPrimes` 覆盖所有双素数输入。`maxWindow` 证明两项同时限制在 2 至 N 时，完整数对规则成立当且仅当 N≤24。证明不依赖等待时间上限。

* `wrongStop` 证明 C(25,2) 在 69 步合并后经 C(27,2)，第 1391 步停于 H(29)。
* `targetStop` 证明题面要求的 C(24,3) 还要先用 1026 步降到 C(2,25)，总计 2417 步才停于 H(29)。
* 假如起点曾到达目标，确定性就要求起点在第 1391 步停机后仍能运行。由此 `firstMiss` 排除任意正步到达，`notSpec` 排除该表作为完整解。

## 复验

依赖 Lean 4.36.0、Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 及 Python 3.10 或更高版本。先在已构建的同版 Mathlib 工程运行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"`，确保路径为绝对路径。再到本目录执行以下命令。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

[check.sh](check.sh) 把五个源码模块复制到新建临时目录，按 [order.txt](order.txt) 单线程严格编译，再逐模块重放内核。[编译与重放日志](logs/check.log) 含 30 次公理查询，仅涉及 `propext`、`Classical.choice` 和 `Quot.sound` 的子集。[audit.py](audit.py) 先核对 Lean 定义和 Python 表的全部 34 个转移槽，再独立复算 2209 个数对、中间配置、3840 个外接串样本和两种精确停机时刻。有限复算只作交叉检查。

本包直接保留 R68 的 Tape68 与 Wheel68，用于纸带语义、模 6 条件和素数引理。具体表和新轨迹的定理均位于 `TM17.Local`。上游归属见 [NOTICE](NOTICE)。研究与复核由 OpenAI Codex 辅助。
