# FullNine17 在右合数回退后恢复完整试除

R78 的 Cap17 把新左项的试除上限固定为 3，会将 209 错认成素数。**这张 17 态表在右侧遇到任意奇合数 q 时，都把左项从 p 改为 p−2，恢复最大试除上限 p−3。** 对于最早可能出现的右奇合数 9，新右项也恰好恢复为 11。若 p−2 是素数就能继续换行，若它是合数就会检出真因子。[separation](src/FullGap.lean) 对任意给定的固定上限和任意大的输入下界，给出同一组输入使旧表误换行、新表检出超出该上限的因子。

**[官网空带题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍未解。** 上面的回退定理从给定候选入口开始。右奇合数大于 9 时，右项编码多留一段。左合数处理也有缺陷。从真正的全零带启动，机器检查完 2+2，下一行遇到左合数 4 时偏离，随后永久左移。这里没有把局部结果外推成整机归约。

## 表和入口

A 至 Q 表示 0 至 16，每组先读 0 后读 1。C0 是唯一停机格。转移由 [CapBase](src/CapBase.lean) 的 `table`、[CapLine](src/CapLine.lean) 的 `ctl` 及 [FullCore](src/FullCore.lean) 的 `control` 组合。

```text
1RI1RA_0LC1RB_---0LF_1RM0LN_1LK1RE_0LG1LF_1LG1LH_0RA1RJ_0RD0RL_0RE0RJ_0RB0LF_1RB1RL_0LO0RL_1RN0LP_1RH1LB_0LQ1LP_0RD1LD
```

记 [j] 为 j 个 1。状态字母放在读头当前格之前。给定 p≥5 为素数，q=u+v+2 为奇合数，1≤d<p。最左侧的两个 0 和最右侧的 0 之外允许任意有限串。

```text
初始候选    00 [p−d] 0 [d] B0 [u+1] 0 [v] 0
右侧出口    00 [p] 0 [q−a] 0 D[a] 0
回退结果    0 1 0 [p−3] B0 1 0 [q−a+2] 0 [a−2] 0
```

a+1 是 q 的最大真因子。D1 和 N 填上原分隔，把标记首格并到左块，清掉第二格，P 扫回左侧。Q1 触发第二次回扫，在 p 的最后三格中留下两个 0。到达左端后 Q0、D0、M1 和 L 把左端重写成满上限输入。由右侧出口起的控制段共 2p+q−a+8 步。见 [restore](src/FullCore.lean) 和 [right](src/FullNine.lean)。

新左项无论多大，下一次试除都从 p−3 开始。新右项按两段格式首先读出 q−a+4。对奇合数 q，这个数等于 q+2 当且仅当 a=2，亦即 q=9，证明见 [cleanIff](src/FullNine.lean)。例如 q=15 的标记为 4，尾部还留两个 1。后续要解决如何将这段纳入右侧试除。

## 同一输入下的差别

| 给定候选 | 完成回退步数 | 后续结果 |
| --- | ---: | --- |
| 139+9 | 1,522,259 | 从上限 136 检查 137，经 137+11 在第 2,980,900 步进入 148+2 |
| 211+9 | 5,264,181 | 从上限 208 检查 209，在第 9,606,435 步得到因子 19 |

表中初始 d=p−1，u=7，v=0。两段带上路径由 [row148 和 row220](src/FullGap.lean) 对任意有限外侧串证明，十进制步数由 [audit.cpp](audit.cpp) 独立模拟校对。209=11×19，220 有分解 197+23。新表检出 209 合数之后的完整下降尚未解决。

[separation](src/FullGap.lean) 还把新旧两张表放在同一个初始配置上比较。沿用 [CapGap](src/CapGap.lean) 的狄利克雷等差数列素数定理构造，对每个界 B 可取任意大的 p，使 p+9 从右项 2 到 8 对应的左项均为合数，p 为素数，而 p−2 为合数，且其每个大于 1 的因子都超过 B+10。旧表在 (p−2,11) 错误换行，新表检出一个超过 B+10 的因子。证明覆盖从 (p,9) 开始的全部合法初始试除上限和 9 的全部输入分段。

## 真正的空带轨迹

[FullBlank](src/FullBlank.lean) 采用 O 起态。第 7 步进入 (2,2)，第 29 步进入 (4,2)。第 48 步发现 4 的因子 2，第 69 步偏到左项 7、右侧全零的输入。第 387 步进入 G，之后向左逐格写 1，永不停机。这里只给 O 的启动结果，未将其重编号成官网初态。

## 复核

使用 Lean 4.36.0 和相容的 Mathlib，令 `LEAN_PATH` 含 Mathlib 与依赖的绝对路径，运行

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
bash check.sh
work="$(mktemp -d)"
g++ -O3 -std=c++17 audit.cpp -o "$work/audit"
"$work/audit" | diff -u logs/audit.log -
```

[检查脚本](check.sh) 在新建目录中严格编译、用 leanchecker 逐一重放 11 个模块，结果见 [check.log](logs/check.log)。独立程序核对 990 个试除输入、1,568 组回退、两个对照例与空带前缀。有限计算不参与全称证明。来源和许可见 [NOTICE](NOTICE) 与 [LICENSE](LICENSE)。
