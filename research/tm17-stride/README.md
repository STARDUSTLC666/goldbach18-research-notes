# Stride17 全部空带启动的分类

[指定输入上的停机定理与步数界](INPUT.md)使用同一套源码，可一并复核。

固定 [Stride17](src/StrideTrial.lean) 的 33 个转移格，允许 J0 取任意动作或停机，允许 17 个状态中的任一个作为全零纸带初态。共有 69 × 17 = 1,173 种组合。

**任何组合在任何时刻都到不了合法的奇数对入口。** [BirthAll](src/BirthAll.lean) 的 `impossible` 同时量化所有奇数 p,q ≥ 3，目标是整个纸带等于 `Dual.pair' p q`，即 `11 0^(p−1) B0 1^(q+1)`，外侧全空。`noEvenRow` 特别排除了每个偶数 n ≥ 6 的标准入口 (n−3,3)。结论限于这种编码、两个奇数及本转移表族。例如，按实际纸带复算，初态 K、J0 = 1RG 恰在第 383 步到达 (6,3)。此时总和为 9，无法用作待测偶数行的起点。

## 哪些组合最终停机

[BirthGoal](src/BirthGoal.lean) 的 `exactClock` 给出 `Rows.HaltAt (board o) (blank s) t ↔ clock o s = some t`。对 `clock o s = none` 的组合，`endless` 证明了每个观察时刻都有配置。按这个表汇总，60 个组合停机，1,113 个一直运行。最大停机时刻是 655 步，由初态 I、J0 = 1RP 达到。上界和达到上界分别由 `clockBound` 和 `attained` 证明。

[BirthAll](src/BirthAll.lean) 先将启动归并为三类 J0 配置。记 S(k) 为读头处在 J 并读 0，左邻依次为两个 0 及 k 个 1，其余格全空。

| 初态 | 到达 S(k) 的步数 |
|---|---|
| J、O、D、P | 分别为 0、1、2、3，均到达 S(0) |
| K | 3 步到达 S(1) |
| A、I | 分别为 4、5 步，均到达 S(2) |
| 其余 10 个初态 | 直接进入 G 或 H 的无限左移 |

每类再枚举 J0 的 69 个填法，结果合计 207 份证明。

- 31 份到达无下一步的配置，81 份到达从此不断左移的配置。
- 69 份在有限次移动后重新出现相同的局部窗口。窗口左侧的任意后缀只会整体保留或增加有限的一段，归纳证明可以无限重复。
- 26 份由 [BirthWays](src/BirthWays.lean) 和 [BirthGrow](src/BirthGrow.lean) 证明。机器从 S(k) 再次进入倒序试除器，小除数的余数条件使其返回 S(k+d)，其中 d 是 1 到 6 之间的固定正整数。重复使用该公式证明了无限运行。

仅知道停机或不停机不足以反推入口不可达。[BirthPath](src/BirthPath.lean) 在逐段证明中额外检查中间配置。成功的奇数行必到达两个 1 块之间只有一个 0 的成功信号，失败则必到达 E1 的规定终态。[BirthTools](src/BirthTools.lean) 的 `cleanSignal` 和 `cleanStop` 从局部位条件或单块条件排除了这两种终点。利用确定性和 [StrideLine](src/StrideLine.lean) 对单行的全称定理，可排除任何时刻经过标准奇数对入口。

## 对空带研究的限制

`criterion` 精确表述这 1,173 种组合与空带目标之间的关系。

```text
Rows.BlankSpec (board o) s ↔ clock o s = none ∧ ¬(∃ n, Rows.Bad n)
```

若某个组合停机，停机挑战要求存在不超过 2 × 655 + 4 = 1,314 的反例。Lean 对 4 到 1,314 的 656 个偶数逐项检查了素数见证，所以这一分支不可能满足挑战。为缩短内核检查时间，数值不超过 36 时直接验证素性，较大数值则检查与所有小于 37 的素数之积是否互素。这个方法依赖 1,314 小于 37²，详见 `ofTest`。若某个组合不停，验证目标就仍需证明不存在任何反例。上述有界计算只排除本表族的停机分支。空带挑战与强哥德巴赫猜想均未由此解决。

## 复验

采用 Lean 4.36.0、Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 和 Python 3.10 或更新版本。先在已构建的同版 Mathlib 工程运行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"`，确保路径为绝对路径，再进入本目录执行以下命令。

```bash
set -euo pipefail
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

[check.sh](check.sh) 会在新临时目录中按 [order.txt](order.txt) 逐个严格编译和重放 26 个模块。随包保留 Stride17 基础模块复验记录及本次新增模块的日志。[audit.py](audit.py) 从 Lean 文件读取转移和时间，独立模拟全部组合至第 1,100 步或更早停机，并复核有限素数见证。无限时间结论只依赖 Lean 证明。归属与许可见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
