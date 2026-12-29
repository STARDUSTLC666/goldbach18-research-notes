# Phase17 · 双素数分支自动合并、合数回退和两条增长轨道

研究对象是 [17 态空带搜索题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)。这里给出可独立复核的局部构造。Lean 已证双素数分支可以把两段数码自动合并成下一行所需的试除出口。**合数回退和空带启动仍未实现**，没有推出官方目标，也没有据此断言强哥德巴赫猜想。

## 机器与纸带

[PhaseCore](src/PhaseCore.lean) 定义 17 个状态 A 至 Q，编号 0 至 16。34 个表项中固定 29 项，包含 E1 真停机。C0、C1、D1、P0、P1 是任意参数。除明确带有回退假设的定理外，结论对每一种填法都成立。[table.txt](table.txt) 是把这五项均取成停机的具体实例，供复算路径使用。

本构造沿用 R86 的 [QueueColor](src/QueueColor.lean) 试除器。改用 `D0=0RO O0=1LO O1=1LJ J0=0RI J1=0LQ Q0=1LI Q1=1LQ`，J 和 O 原先参与合数回退，因此旧的回退证明不再适用。以下从左到右写纸带，`[B:0]` 表示状态 B 读 0。外侧允许任意有限上下文，具体边界参见源码。

| 构型 | 局部纸带 |
|---|---|
| `point p q` | `00 11 0^(p−1) [B:0] 1^(q+1) 0` |
| `accepted p q` | `00 1^(p+1) 0 1^(q+1) [D:0] 00` |
| `out n a` | `00 1^(n−a+1) [D] 1^a 0 111 0`，D 读紧接的第一格 |

在 `point` 上若 p、q 都是素数，并且右侧另有两个可用的 0，则 `twoPrimes` 在 `testTime p + q + 6 + testTime q` 步到达 `accepted`。若 p=1，则 `last` 给出恰好一次转移抵达 E1，后继不存在。

## 复用一次试除

令 n=p+q。对任意 p≥0、q≥2，[PhaseJoin](src/PhaseJoin.lean) 的 `load` 证明从 `accepted` 出发，状态与读符号依次为

```text
D0 O0 O0 O1 J1 (Q1)^(q−1) Q0
```

这 q+5 步把右侧添上两个 1，合并两段，留下 `1^(n+1) 0 111`。再用 `2(q−2)+9` 步完成一次计数回绕，恰好与从除数 q−1 开始检查 n 的截短试除运行 q+2 步所得构型相同。`sync` 给出两条路径的构型等式，`restart` 据此证明经过

```text
2q + 8 + Split.trialCost (q−2) p
```

步到达 `out n a`，其中 a+1 是 n 不超过 q−1 的最大正约数。若 q≥3 且 n 偶，则 2 是候选约数，故 a>0。此时 D 读 1，纸带恰好是左数 n 合数、右数 2 的出口。举例而言，p=5、q=3 时从 `accepted` 到 D1 用 101 步，约数为 2。

[PhaseRows](src/PhaseRows.lean) 明确分开了两个**有条件**结论。

- `rise` 假定 `LeftReturn` 能将所有正的真约数出口复原为 `point (p−1) (q+1)`。在上述双素数、q≥3、和为偶数的条件下，把这个假设用于左数 n 和右数 2，就得到 `point (n−1) 3`，其和为 n+2。
- `reject` 还需 `RightReturn` 处理左为素数、右为合数的出口。两个假设共同足以使失败的候选对更新为同一行的下一对。

这些假设只描述充分条件，尚无一张转移表在这里证明了它们。

## 为什么不能从 (2,2) 这张预置纸带起步

[PhaseTwo](src/PhaseTwo.lean) 证明 q=2 时只能选到约数 1。D 再次读 0，右数 2 的复测又成功。对每个 p，从 `accepted p 2` 到 `accepted (p+2) 2` 恰需 `p²+11p+36` 步，每次消耗右边两个空格，永远不会经过五个自由项。

`start` 是状态 B 上预先写好的 `point 2 2`，外侧全零。`stages` 给出第 i 阶段的左数 `pᵢ=2+2i`，首时刻 24，下一时刻增加 `pᵢ²+11pᵢ+36`。`live` 证明每一步均有定义。第 i 阶段在相对位置 `−(7+2i)` 仍有 1，而每步只能使非零范围向左扩张至多一格。若两个完整构型相同，之后只能出现有限多个早期构型，和这些越来越远的 1 矛盾。`noRepeat` 因此排除任意两时刻重复。

该轨道跳过后续左数的完整试除。这个结论只排除了直接进入该预置初值来执行逐行搜索的方式。官网要求从状态 0 的全零带起步。

## 从第 6 行开始的要求

[PhaseWalk](src/PhaseWalk.lean) 与 [PhaseLadder](src/PhaseLadder.lean) 给出了回退假设下的逐行证明。第 n 行从 (n−3,3) 开始。若 n≥6 有分解，将较大素数放在右边可使其至少为 3。故从 3 开始不会漏检只有一个分拆的偶数。下一个偶数在成功后至少多执行一步才会抵达。失败会落到左数为 1 的边界，下一步抵达 E1 真停。第 4 行由 2+2 单独处理。

[PhaseGoal.conditional](src/PhaseGoal.lean) 包含官网完整 Lean 命题 `PublicGoal`，也验证了交换初态编号为 0 保持每个停机时刻。要应用它，须为**同一张表**给出 `LeftReturn`、`RightReturn` 和从全零带某个起态进入 (3,3) 的运行证明。[PhaseBlank](src/PhaseBlank.lean) 已排除除 C、P 外的 15 个空带起态，无论五个空项如何填充。它们始终有下一步，也没有到达标准候选。充分条件中的左右回退使用精确有限纸带，因此可以另找更宽松的接口。

## 四张具体表在哪一步出错

[两套独立枚举](dfs/README.md) 固定上述 29 项，剩余 5 项各含 68 个动作和一个停机选项，按精确有限左右列表比较。依次要求前三次成功升行和第一次左合数回退，可选表数从 1,564,031,349 降至 20、4、4、0。**枚举覆盖性只由两个程序交叉检查。** 读头走出区间后列表长度增加，不能再精确返回原长度。这个排除理由不适用于两侧无限补零后的相等性。

[PhaseUnit](src/PhaseUnit.lean) 对上述四张表给出全称证明。交换 C、P 只影响名字。以下列一对代表，先读 0 后读 1，P0 可选 `0RI` 或 `0RO`，令 δ 分别等于 0 或 2。

```text
1RA1RK_0LE0RB_1LC0LP_0RO1RC_1LG---_0RF1LM_0LG1LH_0LH0LI_0RA1RL_0RI0LQ_1RN1RD_0RL1RF_1LG1RB_0RN0RB_1LO1LJ_0RI1LP_1LI1LQ
```

- 标记 a=1 且 n≥3 时，`unitReturn` 证明恰用 2n+6+δ 步到达 (n−1,q+1)。若 p 和 3 是和为偶数的素数对，`liftThree` 给出从 (p,3) 到 (p+2,3) 的精确升行时间。`liftPair` 还覆盖 p+q 在 3 至 q−1 之间没有约数的情形。
- 2≤a<n 时，`splitReturn` 证明恰用 2(n−a)+9+δ 步，从 `gate n a l r` 到 `trial (n−a+1) l (one (a−2) (false::r))`。旧的分隔零留在纸带上。对于左数 9 和右数 3，a=2，下一次试除的左数确实是 8，但读头右边紧挨一个 0，本应紧挨五个 1。

| P0 的代表动作 | 到达 (5,3) | 到达 (7,3) | 到达 (9,3) | 到达 9 的合数出口 | 进入右数 2 的增长轨道 |
|---|---|---|---|---|---|
| `0RI` | 150 | 436 | 954 | 1,304 | 3,350 |
| `0RO` | 152 | 440 | 960 | 1,310 | 3,372 |

以上步数从**预置** (3,3) 起算。[PhaseFour](src/PhaseFour.lean) 证明四张表都进入右数 2、左数 5 的构型，外围还残留一串八个 1。[PhaseShift](src/PhaseShift.lean) 证明此后任意旧数据都不妨碍左数反复加 2，整条轨道始终有下一步，且任意两时刻的完整构型不同。另从任意空带起态出发，[PhaseStart](src/PhaseStart.lean) 证明四张表均会漂移，无法到达标准候选。

### 回头再找也不能补救这四张表

[PhaseDeny](src/PhaseDeny.lean) 证明精确列表下的不可达判据。只有宽度过大、未到目标就停机、或已构成周期才足以拒绝，燃料耗尽没有否定效力。[PhaseFour.misses](src/PhaseFour.lean) 将该判据用于四张表。

[PhaseNever.noInfiniteReturn](src/PhaseNever.lean) 则直接比较官网所用的整条双向无限纸带。对四张表中的任意一张，从 9 的上述合数出口出发，任意步数后都不等于标准 (8,4)。增长轨道前的有限段用若干位置的读数排除。随后，[PhaseGuard.retained](src/PhaseGuard.lean) 把任意左侧残留保留到**每一个中间时刻**。八个连续的 1 总在头的左侧，与目标左边的两个 1 不相容。该证明并未对全部五格填法、其他转移表或其他编码给出无解判定。


## 复核

使用 Lean 4.36.0 和对应 Mathlib，令 `LEAN_PATH` 含 Mathlib 及其依赖的构建目录，`PATH` 含 `lean` 与 `leanchecker`。从本目录执行

```sh
sha256sum -c SHA256SUMS
bash check.sh
python3 audit.py
python3 check_four.py
bash dfs/check.sh
```

[check.sh](check.sh) 将 21 个源文件复制到独立临时目录，按 [order.txt](order.txt) 顺序逐一严格编译并运行 `leanchecker`。见 [内核复核记录](logs/check.log) 与各项 `#print axioms`。本包未附带 Lean、Mathlib 或编译产物。

[audit.py](audit.py) 用绝对坐标和独立的试除计步方式核对 121 条双素数路径、624 条合并路径、24 条穷尽停机路径和 q=2 的前 41 个阶段，共执行 4,781,831 次转移。见 [复算记录](logs/audit.log)。有限复算用于检查表和步数，全称命题以 Lean 源码为准。

[check_four.py](check_four.py) 另对四张表复测 4,320 个标记样例、前三次升行和每条后续增长轨道的 31 个阶段，[共执行 438,608 次转移](logs/four.log)。枚举复核需要支持 C++20 的 g++。
