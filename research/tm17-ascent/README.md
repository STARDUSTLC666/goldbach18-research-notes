# Ascent17 从全零带启动，自主换行 23 次

这张 17 态二符号表从全零双向纸带的状态 0 出发。第 46 步到达 (3,3)，第 144 步到达 (7,3)。它连续处理总和 6、10、14、…、94 的 23 行，第 4,350,616 步到达第 98 行。机器自行生成每一行的标记。

**[官网空带题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍未解决。** 每次成功总和增加 4，跳过了 8、12、16 等偶数。遇到右合数时，本表丢失了当前行。第 98 行选中 (89,9)，尽管 98=79+19，机器没有继续寻找这组分解。它最终在第 9,016,449 步进入永久右移。全表没有停机指令。

## 机器与编码

以下是 [AscentCore.lean](src/AscentCore.lean) 中的实际转移表。A 至 Q 对应 0 至 16。各行依次给出读 0 和读 1 的指令，三字符分别表示写入值、移动方向、下一状态。A 是空带起态。没有外部输入，也无需再对符号或状态做变换。

```text
1RO1RL_0LM1RB_1RP0LO_0RA1RE_1LC1RE_1RF1LM_1LH0LG_0LH0LI_0RQ1RL_1LO1LJ_0RN1RD_0RL0RF_0RB1LG_1RN1RB_0RP1LJ_1LE0RI_1RQ1RK
```

候选 (p,q) 以 B 读头为相对坐标 0，格 0 为 0。纸带上为 1 的位置恰为

```text
−p−1，   −p+1 至 −1，   1 至 q+1
```

两端之外均为 0。第一项试除完成后，若 p 为素数，机器利用中间的 0 建立第二项试除入口。若 q 也为素数，读头以 D 到达右端空白。接下来的十步 D0、A0、O0、P0、E0、C1、O0、P0、E0、C1 将右端向外扩展。回程中 J 读取孤立的中间 0，写 1 联通两段。遇到左端连续的两个 0 时，O 读 0，经 P、I、L、F、M 恢复完整试除入口。这一过程中无需预写下一行。

## 对任意输入规模证明的转移

设 n=p+q，T(p) 为完整试除所需步数，a(p) 为 p 的最大真因数减一。令 U=T(p)+q+4+T(q)。下表使用同一张机器，所有时间均从相应候选入口算起。

| 条件 | 到达的候选 | 精确步数 | Lean 定理 |
|---|---|---:|---|
| p≥3 且 p 为合数 | (p−1,q+1) | T(p)+a(p)+2p+7 | [leftComposite](src/AscentPair.lean) |
| p、q 都为素数 | (n+1,3) | U+2n+19 | [cross](src/AscentJoin.lean) |
| p 为素数，q≥2 且 q 为合数 | (n+1,0) | U+a(q)+2n+11 | [rightComposite](src/AscentJoin.lean) |

最后一条将总和改成 n+1，q=0 在此仅表示实际纸带图样。p 为素数而 q=0 或 1 时，分别进入 L 或 F 的永久右移区，见 [zeroExit、oneExit、rayZero、rayOne](src/AscentJoin.lean)。

第 n 行从 (n−3,3) 开始。令 p 是不超过 n−3 的最大素数，Good(n) 表示 n−p 也为素数。[AscentRows.lean](src/AscentRows.lean) 证明了以下规律。

* 当 n≥6 时，左合数下降恰好到达 (p,n−p)。若 Good(n) 成立，即进入第 n+4 行。否则进入 (n+1,0)。
* 对任意 k，若每个 0≤i<k 都有 Good(n+4i)，就能连续换行 k 次。耗时由 blockTime 给出。取 n=6 后，[blankRows](src/AscentRows.lean) 直接从状态 0 全零带计时，另加启动的 46 步。

## 第一次失败及最终去向

[AscentRun.lean](src/AscentRun.lean) 用 Lean 内核核实最初 23 个 Good 条件，再组合上述转移。下表中的累计时间也都在该文件中证明。独立的[绝对坐标模拟](audit.py) 记录了[每行时刻](logs/audit.log)。

| 从空带起累计步数 | 事件 |
|---:|---|
| 46 | 第 6 行 (3,3) |
| 144 | 第 10 行 (7,3) |
| 4,350,616 | 第 98 行 (95,3) |
| 5,669,798 | 尝试 (89,9) |
| 6,077,080 | 右合数路径进入 (99,0) |
| 6,521,190 | 两次下降到 (97,2) |
| 7,045,807 | 双素数路径进入 (100,3)，总和 103 |
| 7,666,924 | 尝试 (97,6) |
| 8,191,617 | 右合数路径进入 (104,0) |
| 8,390,264 | 下降到 (103,1) |
| 9,016,449 | 从此每一步都在 F 读 0、写 1、右移 |

## 保持原轨迹能否腾出停机格

[exactThreshold](src/AscentUnique.lean) 给出精确的步数界。在所有固定编号的 17 态表中，若要求从全零带开始，每个时刻 0 至 k 的状态和以读头为中心的完整纸带都与本表相同，那么这些记录能唯一确定整张转移表，当且仅当 k≥2958。

证明对 34 个读位动作各选一个时刻和一个观察格。观察格排除相反的读头方向，随后可从后继配置读回写入值与新状态。反向界由仅把 E1 改成停机的表见证。它与原表一致到第 2957 步，随后停止，因而在第 2958 步才与原表不同。这个结论允许后续设计改变中间轨迹或候选编码。

## 复核

使用 Lean 4.36.0、Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 和 Python 3.10 或更新版本。先在已构建的同版 Mathlib 工程中执行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"` 并确认各依赖使用绝对路径，再进入本目录运行以下命令。

```sh
set -euo pipefail
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

[check.sh](check.sh) 在临时目录严格编译并用 leanchecker 重放 [11 个模块](order.txt)。[编译与重放记录](logs/check.log) 列出关键定理依赖。机器定理不依赖 Python 的模拟结果。来源与许可见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
