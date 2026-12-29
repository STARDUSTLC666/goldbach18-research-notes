# Square17 和 Square16 在同一张稀疏纸带上逐行搜索

**单次运行，状态 0 起步，从 4 开始依次检查每个偶数。** 两台二符号机使用同一张指定的无限双向纸带。每行只预置三个 1。纸带编码行长，全部素数判断和回退由机器完成。

| 表 | 严格结论 | Lean 定理 |
| --- | --- | --- |
| Square17 | 遇到首个无分解的偶数时真正停机。若执行 t 步后停机，该偶数 n 满足 n≤t | [accurate、reduction](src/DenseSquare.lean) |
| Square16 | 32 个转移全有定义。完整配置发生重复当且仅当存在偶数反例，首个反例导致二步循环 | [total、loopAt、cycleIff](src/DenseOrbit.lean) |
| Dense16 单行版 | 只需在四个位置写 1。对任意 n≥3，停机当且仅当 n 有两素数分解 | [endsIff、haltsIff、repeatsIff](src/DenseRow.lean) |

**[官网 17 态全零带任务](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍然开放。** Square17 需要预先给出无穷多个 1。在真正的全零纸带上，它的 A0 永远写 0 右移，读头相对配置从第一步起就重复。[DenseTarget](src/DenseTarget.lean) 的 `supplied` 给出把公开命题的初始带改为指定输入后的证明。`publicShape` 对齐原题，`genuineBlank` 证明若坚持用这张固定表和真正的空带，满足原规约等价于强哥德巴赫猜想本身。这里未证明猜想。

## 多行输入

令读头坐标为 0。初始的 1 恰在

```text
0, 1, 2, 3
k²−17, k²−14, k²−13     对每个整数 k≥5
```

其余格全为 0，负坐标也全为 0。前几组为 (8,11,12)、(19,22,23)、(32,35,36)。[marks](src/DenseSquare.lean) 逐点证明了这个坐标公式。前三步执行 A1、K1、D1，随后 O 读 1，右邻开始第一个记录。

以 `[n]` 记 n 个连续的 0。除了开头四个 1，初始带由以下记录依次连接而成。

```text
[n] 10011     n = 4, 6, 8, ...
```

第 n 行的记录长 n+5，末尾的 1 是下一次 O 入口。第一行的入口用坐标 3 的 1。与原 Relay17 的 n+11、每行 5 个 1 相比，这个设计减少了 6 格和 2 个标记。它仍依赖外部行长。R80 的 Beacon17 用两次运行和周期输入让每行只消耗固定四格，解决的是另一处困难。

## 转移表

A 起各字母对应从 0 起的状态号。每组依次给出读 0、读 1 的动作。三字符依次为写入位、方向和目标状态。`---` 表示未定义。

**Square17** 使用 [sparse](src/DenseSquare.lean)，A 起步，E0 唯一停机。

```text
0RA0RK_1RB1LE_1RC0LB_0LP1RO_---1LG_1RF0LM_1LH0LG_0LI0LH_0RL1RA_0RQ1RJ_0RN0RD_1RL0RF_0RB1LG_1RN1RB_0RM1RJ_0LP1LJ_0RC1LP
```

**Square16** 使用 [packed](src/DenseOrbit.lean)，A 起步。

```text
0RA0RK_1RB1LM_1RC0LB_0LP1RO_0RC1LP_1RF0LM_1LH0LG_0LI0LH_0RL1RA_0RE1RJ_0RN0RD_1RL0RF_0RB1LG_1RN1RB_0RM1RJ_0LP1LJ
```

## 逐行机制和时间

1. 初始记录中的 `[n]` 由 J、Q 保留头两格，C 扫过剩余 n−2 格，将它们改写成 1。C1 再加一个 0，左移进入 B。由 O1 开始共 n+2 步，得到本行第一个候选 (n−2,2)。[DenseTight](src/DenseTight.lean) 证明左端保留两个 1 就够完成回退，因此 O 可直接转入 J。底层试除证明沿用 Split17 的相反符号约定。[conjugate](src/DenseSquare.lean) 逐步证明两种约定等价。
2. 逐一试除候选的左右两项。遇到合数，两条失败路径都把 (p,q) 改成 (p−1,q+1)。首个双素数候选给出右项最小的分解，并在当前记录末尾回到 O1。若一直没有分解，在 p=1 处走到 E0 停机。外侧任意续串在本行结束前不影响计算，见 [scan、accepted、rejected](src/DenseBlock.lean)。
3. 设 `lineTime(p,q)` 为 [SplitLine](src/SplitLine.lean) 的精确搜索步数。第 n 行总步数是 `cost(n)=n+2+lineTime(n−2,2)`。若首个无分解的偶数是 4+2j，真正停机时刻为 `3+Σ_{i=0}^j cost(4+2i)`。这里计成功执行的转移，抵达未定义格后不另加一步。见 [prefixEnd](src/DensePrefix.lean) 和 [exactTime](src/DenseStream.lean)。
4. 压缩到 16 态时把旧 E 并入 M，把旧 Q 改名为 E。每个原本成功的转移都能投影到压缩表，写入、移动、步数均保持。旧 E0 停机被 M0、B1 两步还原整带和状态的循环替代。
5. 若各行都成功，控制段每次装入 n 时会连续 n−2 次使用 C0，随后读到 C1。任何一次配置重复都会让未来的“状态和读到的位”以某个固定间隔重复。在足够晚的一行，把最后的 C1 向前移该间隔会碰到 C0，产生矛盾。[wide](src/DenseWindow.lean) 和 [noRepeat](src/DenseOrbit.lean) 将这个论证落实到所有时刻。

## 四个标记的单行判定

**Dense16** 使用 [table none](src/DenseCore.lean)，从 C 状态起步，O0 唯一停机。它采用 Split17 原符号约定，其停机方向和输入都与上面的 Square17 不同。

```text
1RK1RA_0LM0RB_1LB0RC_0RO1LP_0LP1RC_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RE_1RD1RN_1RF0RL_0LG1RB_0RB0RN_---1RM_0LJ1LP
```

对任何 n≥3，初始带恰在 −n、1−n、1、2 写 1。C0 一步准备好 (n−2,2)。若有分解，机器在 `1+lineTime(n−2,2)` 步后停机。输出以读头为原点，两个连续 1 块的坐标分别为 [−n−4,−b−4] 和 [−b−2,−2]，其中 b 是最小右项。若无分解，同一时刻进入二步循环。

## 复核

使用 Lean 4.36.0，令 `LEAN_PATH` 含兼容的 Mathlib 及依赖的绝对路径，在包内执行

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

[check.sh](check.sh) 在临时目录中严格编译、逐个用 leanchecker 重放 18 个模块。[内核记录](logs/check.log) 附关键定理的公理依赖。[独立模拟](audit.py) 直接执行三张表，交叉核对至 40 的样例和计时。人为接入 4、27 两行时，Square17 在第 59,722 步 E0 停机，Square16 在同一时刻和两步后都处于 M0。27 是专门构造的奇数测试。有限模拟仅用于核对实现，全部一般命题由 Lean 证明。

试除内核沿用 skayla2007 与 OpenAI Codex 的已验收 18 态构造及本仓库 Split17、Fold17、Gather17 等工作。见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
