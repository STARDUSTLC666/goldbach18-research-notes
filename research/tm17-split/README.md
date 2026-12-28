# Split17 的整行搜索与单格复位障碍

这张 17 态表完成了单行搜索。初始数对为 (p,q) 时，左数逐次减 1，右数逐次加 1。机器会找到剩余候选中右数最小的双素数对，或在候选耗尽后停机。结论对任意 p≥1、q≥2 和全部 69 种 O0 指令成立。

**接到下一行的障碍已经定位。** 固定表中其余 33 格，从总和 12 的首个双素数出口 (7,5) 出发，无论 O0 填什么、运行多久、途中使用多少次 O0，都不可能到达总和 14 的首个双素数出口 (11,3)。因此，任何起始总和不超过 12、要求按下述规则逐行复位的构造都要改动别处。主定理见 [Obstruction17](src/Obstruction17.lean) 的 `signalBarrier`、`noFourteenEntry` 和 `singleSlotObstruction`。

这里研究[17 态空带搜索题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)的一种内部编码。它没有解决完整任务，也没有给出所有 17 态机的下界。没有假设强哥德巴赫猜想成立。

## 与 2026 年 12 月 28 日的新题对齐

[官方讨论 #15484](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484) 更新后，除停机等价外，若执行 t 步后停机，必须给出一个不超过 2t+4 的偶数反例。

[Bound17](src/Bound17.lean) 的 `timedWitness` 证明，若从总和 s 的合法入口再走 t 步便停机，则有反例 n 满足 s≤n≤s+2t。每进入下一行，剩余步数至少减 1，总和只增加 2。若从空带用 b 步进入首行，另证 s≤2b+4 即可。`timedCriterion` 同时推出两个方向和步数界，允许 b=0。

[Target17](src/Target17.lean) 保存核对当时的[公开命题](https://www.goldbach.tech/api/task?lemma=L-goldbach-tm-goldbach17-blank-search)。`matchesGoal` 用 `Iff.rfl` 核验了整条 Lean 目标。`submissionCriterion` 是带前提的归约，仍须为同一张状态 0 启动的表提供启动、扫描、复位等证明。下文 K 启动只作实验。

## 复位到底要做什么

[Row17](src/Row17.lean) 和 [Driver17](src/Driver17.lean) 只对确定性单带机的整带行为提出条件，不限制状态数。若有单行搜索规则、空带启动、初始总和之前各偶数的分解证明，再加上以下复位规则，`Rows.criterion` 就给出停机与存在反例的双向等价。

* 每个偶数只需处理搜索顺序中的首个成功数对。无需从其余双素数对复位。
* 允许从下一行中途开始。唯一的数论条件是此前被跳过的每个右数都不能成功。例如总和至少为 6 的偶数行，可以直接从右数 3 开始。
* 前向推论用停止前剩余步数严格递减，反向推论用到给定反例的距离递减。两个方向都不依赖有限运行截止值。

[SplitLine](src/SplitLine.lean) 的 `firstOIff` 还给出第一次读到 O0 的准确时刻与整带。若余下候选没有双素数，`exhaustedIff` 证明机器在 E1 停止，非零格恰为 {−1,0}∪[2,p+q+1]，并且从未访问 O0。

## 为什么反复借用 O0 也绕不过去

若真能从 (7,5) 复位到总和 14 的任意合法入口，单行定理就会强制之后到达 (11,3)。这里 12 的更早右数 2、3、4 都失败，14 的右数 2 失败。证明直接排除了两个出口之间的可达性。

| O0 情形 | 数量 | 不可达的理由 |
|---|---:|---|
| 缺失 | 1 | 当前格即停 |
| [到达 E1 或进入空白射线](src/Finite17.lean) | 29 | 逐段检查所有可能经过的 O0，24 种停机，5 种在 J 上向右无限扫零 |
| [有限个读头附近的字样](src/Window17.lean) | 17 | 任意左侧余带下，字样集合对返回操作封闭，每次都能指出一个与目标不符的格子 |
| [右侧一段持续增长](src/Stretch17.lean) | 22 | [Band17](src/Band17.lean) 证明增长递推，包含试除 1 和奇数试除 2 的情形。无需限制增长轮数 |

[Guard17](src/Guard17.lean) 组合包含起点、不含终点的安全区段。[Orbit17](src/Orbit17.lean) 以任意查询时刻为归纳参数，处理无限多次正长度回返。逐段核验用 O0 未定义的表认证不碰 O0 的区间，再单独检查 O0 处的指令和整带差异。Python 提供的中间配置全都要通过 Lean 检查。

## 一次真实空带启动

取 O0 为 `1LL`、起态为 K。规范化为 A 起态只需互换 A 和 K 的名字，包括所有跳转目标。[AuditSplit.py](AuditSplit.py) 同时列出两种记法。

| 已完成步数 | 实际配置 |
|---:|---|
| 1,143 | `pair' 8 2` |
| 1,320 | `pair' 7 3` |
| 1,662 | `signal 7 3` |
| 14,609 | E1，非零格为 {−1,0}∪[2,29]，无下一步 |

[KStart17](src/KStart17.lean)、[KTrace17](src/KTrace17.lean) 和 [KBlock17](src/KBlock17.lean) 证明这次启动有效，随后从 (7,3) 的出口永远到不了 (7,5) 的出口，连总和 12 的任意合法入口也无法到达。停机带上的数值不能当作任何哥德巴赫反例。


## 表和整带约定

沿用 [skayla2007 的已收录 18 态工作](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/72da4dbca55f66fa6244700cfb5bf848726a9e13/lean/Conjectures/Goldbach/TmGoldbach18BlankHalt.lean) 的倒序试除原理。删除原 Q，原 R 改名 Q。改变 K0、D0、D1 和原 R0，保留 O0 待定。表中每行先读 0 后读 1，`---` 表示没有下一步，`???` 表示任意指令或空缺。A 至 Q 分别为 0 至 16。

```text
A 1RK 1RA    B 0LE 0RB    C 1LB 0RC    D 0RO 1LP
E 0LG ---    F 1LM 0RF    G 1LG 0LH    H 1LH 1LI
I 0RA 1RL    J 0RJ 1RQ    K 1RD 1RN    L 1RF 0RL
M 0LG 1RB    N 0RB 0RN    O ??? 1RM    P 0LJ 1LP
Q 0LP 1RC
```

[SplitView](src/SplitView.lean) 用 `Fin 17 × (ℤ → Bool)` 描述配置。读头坐标始终为 0，以下区间包含两端，列出所有值为 1 的格子，其余格子均为 0。

| 配置 | 状态 | 非零格 |
|---|---|---|
| `pair' p q` | B | {−p−1,−p} ∪ [1,q+1] |
| `signal p q` | O | [−p−q−4,−q−4] ∪ [−q−2,−2] |

相对上游的数对编码，右段多一格 1。p=1 时 B0 左移即读到 E1，下一步无定义，见 `boundary`。

## 证明与精确时刻

[SplitBase](src/SplitBase.lean) 和 [SplitTrial](src/SplitTrial.lean) 证明递减试除。每轮检验 d=e+1 是否整除 n=e+t+2，依次移动余数标记。终止时停在 D，标记 a 满足 a+1 为 n 的最大真因子。[SplitJoin](src/SplitJoin.lean) 证明 a=⌊n/n.minFac⌋−1，因此 a=0 恰好等价于 `Nat.Prime n`。左右段都从 d=n−1 开始试除，右段也允许 q=2。

记 T(n) 为 `testTime n`，由 `trialCost (n−2) 0` 递归给出，R(n)=T(n)+n−a+2。[SplitTape](src/SplitTape.lean) 证明下表。所有步数均从输入的 B0 起算。

| 条件 | 到达配置 | 步数 | 定理 |
|---|---|---:|---|
| p 为合数 | `pair' (p-1) (q+1)` | R(p)+p+5 | `leftComposite` |
| p 素，q 合 | 同上 | T(p)+q+2+R(q)+(p+4)+(p+5) | `rightComposite` |
| 两项均素 | `signal p q` | T(p)+q+2+T(q)+1 | `doublePrime` |

左项通过后，D0、O1、M1 和连续 q−1 次 B1 进入右试除。右项被拒时，P0、J1、Q0 和连续 p+1 次 P1 将机器送回左项被拒时的同一配置。两种拒绝最后都走 P0、两次 J0、J1、Q1、p−1 次 C1 和 C0。

[SplitFirst](src/SplitFirst.lean) 的 `independence` 以 O0 空缺时的运行作为共同前缀，证明 O0 的所有 69 种填法在该段完全一致。`firstSignal` 证明双素数出口是第一次访问 O0。`noSignal` 证明两种下降在给定时刻之前及当时均不访问 O0，未主张普通下降是首次到达其目标。

## 复验

Lean 4.36.0，Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，Python 3.10 或更新版本。在已构建的同版 Mathlib 工程运行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"`，确保路径为绝对路径。进入本目录后执行以下命令。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -I -B audit.py | diff -u logs/audit.log -
python3 -I -B AuditSplit.py | diff -u logs/AuditSplit.log -
python3 -B makeTrace.py | cmp - src/KTrace17.lean
for part in Finite Window Stretch
do
  python3 -B "gen$part.py" | cmp - "src/${part}17.lean"
done
```

[check.sh](check.sh) 在临时目录按 [order.txt](order.txt) 单线程严格编译 22 个模块，逐个内核重放。[前 20 个模块的日志](logs/check.log)与[新题归约的独立复验](logs/target.log)中全部公理查询仅涉及 `propext`、`Classical.choice` 和 `Quot.sound` 的子集。[audit.py](audit.py) 直接读取 Lean 表，以绝对坐标和单独的倒序除数循环核对中间 D 配置、整数纸带、出口与步数。主样本 p=1 至 24、q=2 至 24 共 552 对，还单列若干配对检验较长轨迹。有限复算只作交叉检查。

上游表和倒序试除归属 skayla2007，采用的版本为 Apache 2.0 收录提交 `72da4dbca55f66fa6244700cfb5bf848726a9e13`。修改和第三方归属见 [NOTICE](NOTICE)。研究和复核由 OpenAI Codex 辅助。
