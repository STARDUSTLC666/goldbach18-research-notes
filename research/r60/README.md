# R60　18 态启动修复与 25 的接线限制

**#9250 仍未解决。** 找到一张空带 31 步启动、任意单位输入 10 步精确停机、全部双素数输入能合并的 18 态表。两个参数均在 2 至 24 时全部更新正确。它在 C(2,25) 错误合并，且无论多等多久都无法到达规定的 C(1,26)。连续正确上限仍为 24。

## 1　先压缩到 17 态，再补启动

[17 态底表](boot.md)的单位分支只需 8 步。允许任选起态时，启动到 C(2,2) 所需预置 1 的最小数目是 2。保持全部旧动作再增一态，仍无法空带启动。

[单项修复](ignite.md)把 B0 改为 0RR，新增 R 行的两个动作是 1RK 和 1LD。从 F 空带出发，31 步到数对入口 O 的 C(2,2)，A 为停机状态。这是对指定底表恢复启动的最小旧动作改动数。另两种 18 态接线都保留一个完全自由的转移项。

## 2　修复首个错误的限制

* [接线和证书](patch.md)给出指定 25 个旧动作固定时必须同时改动的一对动作，允许任意多新增状态。只固定 16 个读 1 动作时，18 态的正确更新必须在 C(2,25) 的次块每 8 格内擦写，至少涉及三个不同位置。
* 在有带窗和步数限制的 703,428 张表的搜索中，86 张通过三个初筛样例。Lean 以错误停机、跨输入相遇或重复配置逐一排除这 86 张。没有把搜索超时当成失败证明。
* [普通更新的必要条件](drop.md)不依赖上述底表。任意满足全部数对及停机规则的 18 态表，对从 2 起任意连续 210 个底数，至少 48 个底数的所有二次及更高次幂都要求逐窗擦写。固定 R56 十一行的版本把 48 提高到 70。另有只需检查 25、27、97 三个输入的条件判据。
* [无限纸带的相遇与逃逸](seed.md)给出单侧重复排除法。示例只固定 13 个转移项就能排除任意补全，即使完整的相对配置尚未重复。

## 3　指定原机的单格观测

指定原机以 R 从空带出发，与上面的挑战候选表不同。[四个样本](flow.md)将完整配置永不重复等价地表述为同一格在 t、t+1、t+5、t+61 四个时刻永不读出 0101，此处对所有格和所有 t 量化。前三个样本为 010 时，已证明 t+5 至 t+60 一直为 0。第 61 步是否也必为 0 仍待证明。

## 4　复验

[45 个新增 Lean 模块](new/order.txt)全部通过[严格编译](logs/compile.log)和[内核重放](logs/kernel.log)。132 项公理查询只出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。使用 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。历史源码包含改编自 Google DeepMind Cryptids 的组件，见 [Apache 2.0](LICENSE)。使用 GPT-6 与 Codex。

先按 [R56 说明](../r56/README.md)准备 Lean 和 Mathlib 的绝对路径 `LEAN_PATH`。从本仓库的 `research/r60` 运行以下命令。[脚本](check.sh)默认在临时目录编译 R56、R57、R58、R59 的公开依赖。已有缓存时可同时指定 `R56_BUILD`、`R57_BUILD`、`R58_BUILD`、`R59_BUILD` 为对应的绝对目录。复用缓存前请确认编译环境与源码相同。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
REPLAY=1 bash check.sh
python3 -B new/BootVerify60.py | diff -u logs/compact.txt -
python3 -B new/PatchAudit60.py <logs/boards.txt | diff -u logs/patch.txt -
```

复跑有限搜索另需 C++17。可在临时目录中生成程序及结果。

```bash
D="$(mktemp -d)"
g++ -O3 -std=c++17 new/IgnitePatch60.cpp -o "$D/patch"
"$D/patch" >"$D/boards.txt"
diff -u logs/boards.txt "$D/boards.txt"
python3 -B new/PatchAudit60.py <"$D/boards.txt" | diff -u logs/patch.txt -
```
