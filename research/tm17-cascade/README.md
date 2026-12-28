# Cascade17 从一对素数到下一行

这张 17 态二符号表把左合数下降、双素数复位和下一行的第一次下降接在一起。起点是一条写有当前行的有限纸带，后续没有预先写入的行。Lean 证明了这些动作的精确时间和连续执行的条件，也证明了本表必然遇到无法处理的右合数。**空带启动、右合数回退和停机仍未解决。**

```text
0RK0RA_0RB1LM_1LJ0LP_0RE1RQ_0RE0LC_0LM0RF_1LG0LH_1LI1LH_0RL1RA_0LJ1RI_0RD1RN_1RF1RL_0LG1RB_0RB0RN_1RP1LE_1LO0LB_0RL1RO
```

## 两种可组合的动作

[机器定义](src/CascadeCore.lean) 使用 A 到 Q，每段先写读 0 的动作，再写读 1 的动作。`[m]` 表示连续 m 个 0，状态字母置于当前格之前。外侧允许任意有限串，未写部分均为 0。标准对 `pair p q` 的图样为 `1 0 1 [p−1] B1 [q+1] 11`，标准行 `input n` 为 `pair (n−3) 3`。

| 条件 | 动作 | Lean 定理 |
|---|---|---|
| p≥3 合数 | (p,q) → (p−1,q+1)，两侧外串不变 | [leftComposite](src/CascadeDown.lean) |
| p、q 都为素数，q≥3，n=p+q 为偶数 | (p,q) → (n−1,3)，右侧只消耗两个 0 | [cross](src/CascadeDown.lean) |
| p 为素数，q≥3 合数，右端标记以外全零 | 在 B 或 E 进入永久右移 | [rightEscape、escapeDrift](src/CascadeDrift.lean) |

成功时两次完整试除留下 `1 [p+1] 1 [q+1] D11`。沿用 Bridge17 的[十步复位](src/CascadeUp.lean)，把它改成 `1 [p+1] 1 [q−1] B1 000 11`。此时左项为 n，试除上界为 q−1。上界至少为 2，n 又为偶数，一定能查到大于 1 的因子。随后左合数动作返回标准行 (n−1,3)，总和恰好为 n+2。

设 T(p) 为完整试除时间，a 为本次试除上界内的最大因子减一。合数返回只需再走 a+2p+5 步。跨行动作的总时间是

```text
T(p) + (q+4) + T(q) + 10 + trialCost(q−2,p) + a + 2n + 5
```

其中最后的 a 来自对 n 的缩短试除。[cross](src/CascadeDown.lean) 同时证明了该因子的最大性。

## 连续执行和结构障碍

对偶数 n≥6，令 p 为不超过 n−3 的最大素数。`Good n` 表示 n−p 也是素数。控制器从 (n−3,3) 逐次降低左项，首次到达左素数时恰好选中 (p,n−p)。若成功，右项在右项至少为 3 的所有素数分解中最小。

* [block、rows](src/CascadeRows.lean) 对任意 k 证明，若 n 到 n+2(k−1) 的各偶数都满足 Good，则同一台机器可连续转入 n+2k。block 保留两侧外串并消耗右侧 2k 个零。rows 用原始双向无限纸带语义证明右侧全零即可。
* [driftIff](src/CascadeRows.lean) 证明从标准行最终永久右移，当且仅当后续某行不满足 Good。这里的漂移是存在某个时刻，从此每一步都保持固定状态 B 或 E，向右移动并写 0。
* [alwaysDrifts、longFailures](src/CascadeBarrier.lean) 使用阶乘构造素数间隙。每个偶数标准行最终都会漂移。甚至存在任意远、任意长的连续偶数区间，其中每一行单独启动都在本行遇到右合数。
* [blindSpot](src/CascadeSieve.lean) 对任意固定上限 B 和任意远的阈值，构造更大的素数 p 与素数 r>B，使偶数 p+r² 在所有初始右项 0≤j≤B 下，都会先遇到左素数对 (p,r²) 并漂移。右项 r² 没有介于 2 和 B 之间的因子。单纯调整有限种起点或在这一次右项试除前增加固定上限的整除预筛，仍会遇到这些右合数。此结论限于保留原有下降和选取规则的设计。

## 可复核的首例与局限

从 (3,3) 的标准入口开始，[firstRows、row98、exit98](src/CascadeExample.lean) 证明 6 到 96 的 46 个偶数都能进入下一行。第 98 行首次选中 (89,9)，检查完 9 的合数标记后，再走 525 步就进入 E 的右移段。98=79+19，两个加数都是素数。这一失败仅说明当前控制忽略了其余候选。

独立的[绝对坐标模拟](audit.py) 记录了整段运行。以下累计步数属于有限复核。

| 事件 | 累计步数 |
|---|---:|
| 到达第 98 行 (95,3) | 10,001,594 |
| 到达 (89,9) | 11,320,764 |
| 得到 9 的合数标记 | 11,727,837 |
| 进入持续右移的 E0 | 11,728,362 |

[noBlankEntry、rays、total](src/CascadeBlank.lean) 证明 17 种空带起态都在第 6 步落入单向移动区，任意时刻均无法到达标准行，并且不存在停机指令。[coverage、occupied](src/CascadeCoverage.lean) 进一步证明上述 (3,3) 起跑的前 1288 步已执行全部 34 个读位动作。完整保留这段逐步轨迹的 17 态表无法空出任何一个动作作为停机格。该证明允许未来的设计改变中间轨迹。

## 复核

使用 Lean 4.36.0、Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 和 Python 3.10 或更新版本。先在已构建的同版 Mathlib 工程中执行 `export LEAN_PATH="$(lake env printenv LEAN_PATH)"`，确保路径为绝对路径，再进入本目录执行以下命令。

```bash
set -euo pipefail
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

[check.sh](check.sh) 在临时目录中逐个严格编译并用 leanchecker 重放 [order.txt](order.txt) 所列模块。Lean 证明不依赖模拟输出。记录见 [logs/check.log](logs/check.log) 与 [logs/audit.log](logs/audit.log)。来源和许可见 [NOTICE](NOTICE) 与 [LICENSE](LICENSE)。
