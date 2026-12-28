# TM18 · R57　同一张表做两种整除检测

[手机逐步模拟](空带轨迹.html)　[动作表](boot.md)　[扫描能力](scans.md)　[一般时间下界](seed.md)　[原机](flow.md)　[失败行约束](local.md)　[R56](../r56/README.md)

**原指定 R 起态机从全零带出发是否永不重复，仍未解决。** [#9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250) 的完整 18 态构造也仍开放。以下结果分别针对一张新构造、几个扫描模型、满足行为规格的任意表和原指定机器。

## 1　一张能通过全部 2 至 24 数对测试的 18 态表

取 [R56 控制器](../r56/new/Port56.lean)。新接线在第四格暂写 0，向右查奇偶，向左查模 3，再恢复这一格。放行 2 和 3。其他参数当且仅当不被 2、3 整除时放行。只用七个可编程状态，仍保留原有十一行。完整动作表和推导见[构造说明](boot.md)。

| 性质 | 已证明的结论 |
|---|---|
| 空带启动 | 从 F 出发第 32 步在 O 到达 C(2,2) |
| 单位输入 | 任意规定的 C(1,q) 在第 6 步到达精确输出并停机 |
| 双素数合并 | 对所有素数 p、q，经过 6(p+q)+12 步到达 C(p+q,2) |
| 全部数对更新 | 在 2≤p,q≤24 时正确。C(2,25) 永远不能到达规定的 C(1,26) |
| 空带全程 | 不停机，完整构型两两不同，且遇到无穷多个错误 |

**空带上实际发生的错误。** 第 2,510 步到 C(25,3)。25 是合数，应普通更新到 C(24,4)。这台机器在第 2,690 步合并到 C(28,2)，此后不会补达 C(24,4)。[timedTrap](new/BootClock57.lean) 对任意自然数 i 证明，第 $2850i^2+5430i+2510$ 步位于 C(25+30i,3)，从此输入永远到不了规定的普通目标。见 [exactDrop](new/BootExclusive57.lean)、[空带无重复](new/BootOrbit57.lean)和[有限轨迹](logs/boot.txt)。

## 2　只读和改写的精确界

- 若仅能观察同一自映射的第 q−3 次幂，即便能查询全部起点，连续正确至 25 也[至少需要 10 个元素](new/BootSymbol57.lean)。10 个元素在这个抽象模型中足够。上表用两环和三环达到 5 至 9 元模型的[精确上限 24](new/BootNine57.lean)。
- 若每路各用独立的七元转移和一个起点，允许任意联合判断，1、2、3、4、5 路的[最大连续右端](new/TrackExact57.lean)分别为 24、48、214、426、436。再加路数仍分不开 17 和 437。
- 若允许改写，令 m 为完整扫描次数，每次有 k 个控制状态，整段有 p−3 格。端点可联合检查各次扫描的状态，末带可要求全零。在该模型中，能可靠接受素数 p≥4 而拒绝全部合数参数，恰好要求 $p-3<k^m$。下界来自[边界向量重复](new/SweepGrid57.lean)，达到下界的构造[每 k 个标记留一个](new/SweepTight57.lean)。

[扫描说明](scans.md)逐项列出假设。抽象模型能判对更多样本，仍要为实际转移表安排端点控制、恢复与回写。

## 3　一般机器和指定原机

**任意满足数对规则、单位输出和停机的 k 态表。** 固定一个正偶数差 d，任给倍数 A、门槛 B，存在一条[等差数列](new/SeedFixedGap57.lean)上的 p，使 p 和 p+d 都是大于 B 的互质合数。对这两个参数的两种次序，每次同和严格下降的步数均超过 A 倍输入宽度。另一方面，一张[满足完整规格的 28 态表](new/SeedFast57.lean)在偶数首项 p≥4 时恰用 2p+4 步更新。不能向所有状态数和所有大双合数推广超线性下界。见[两侧拼接证明](seed.md)。

**指定的 R 起态机。** 仅看每步读到的一位，原机无重复等价于每个 n≥72 至少有 $n^3/729$ 个不同的 n 位词，且至少 $n^2/64$ 个可以后接不同的位。见 [every_length](new/FlowGlobal57.lean)。若第 k 行有六步失败信号，取 $8x\le k$，$m=k+2x+4$，在 $m\le n\le \lfloor k^2/2\rfloor$ 内，单在这一行的信号前就要出现至少 $(n-m)(x^2-1)$ 个不同的 n 位词。这个下界可达关于行号 k 的四次量级。[同格分岔](local.md)还要求若干窗口的头位置、状态、读位全程相同，随后在物理格 k−1 读出相反位。仍缺少与该下界冲突的独立上界。

## 4　复验

[61 个新增 Lean 模块](new/order.txt)均通过[严格编译](logs/compile.log)及[逐个内核重放](logs/kernel.log)。167 处公理查询只出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。使用 Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本轮使用已编译的历史依赖。`UnarySampleKit` 与[公开工具](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/8ccdc9a68d32299b977698ecd95eec9991fedafa/tools/UnarySampleKit)的本体逐字节相同。来源还包括 R56 保留的研究笔记与改编自 Google DeepMind Cryptids 的组件，见 [Apache 2.0](LICENSE)。使用 GPT-6 与 Codex。

先按 [R56 说明](../r56/README.md)准备 Lean 和 Mathlib。从仓库的 `research/r57` 运行下列命令。脚本在临时目录编译 R56 的公开依赖集合，并使用该缓存严格复验本轮模块。若已构建过 R56，可以提供含 `Split56.olean` 等模块的绝对目录 `R56_BUILD`。执行时间取决于历史依赖是否已有缓存。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
REPLAY=1 bash check.sh
python3 -B new/BootVerify57.py | diff -u logs/boot.txt -
python3 -B new/tracks57.py | diff -u logs/tracks.txt -
node new/mobile57.cjs | diff -u logs/mobile.txt -
```

手机演示可下载 HTML 后离线打开。Python、Node 和[三组 C++ 搜索](logs/search.txt)仅作有限核查。搜索节点数包含未填满的分支，预算、带窗及复算方法见[构造说明](boot.md)。
