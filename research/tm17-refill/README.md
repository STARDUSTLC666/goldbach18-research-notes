# Refill17 通过截短试除补回左项

R78 改动了 Recover17 的三条控制指令，保持 17 态和二符号。现在可以从双素数 (p,q) 出发，把左项从 p 补到 p+q+1，右项设为 3。这个转移对两个加数的大小都没有上限。

**两种 O0 指令实现固定的 n+4 复位，第三种指令实现空带启动及可反复执行的复位。** 三者共用的右合数处理仍有缺陷。空带版本实测经过 (139,9) 后进入 166 行，跳过了 148 行剩下的候选。Lean 同时证明了这段具体路径和空带轨迹永不停机、永不重现。该增长机制与强哥德巴赫猜想的真假无关，17 态空带搜索仍未解决。

## 表与输入

```text
1RK1RA_0LE0RB_0LJ1LC_0RO1LC_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RQ_1RD1RN_1RF0RL_0LG1RB_0RB0RN_???1RK_1LB0RP_1LP1RP
```

按 A 至 Q 编号 0 至 16，每组先读 0 后读 1，E1 未定义。问号位是 O0。相对 R77 的表族，J1 改为 1RQ，Q0 固定为 1LP，O0 留作参数。普通转移计一步。[RefillCore](src/RefillCore.lean) 给出定义。

以 [k] 表示 k 个连续的 1，状态字母读取右邻格。省略外围的零。用 n 表示 p+q。

```text
entry p u k      11 0^(p−1) B0 [u] 0 [k] 0       q=u+k
signal p q       [p+1] 0 [q+1] D0
row n            entry (n−2) 2 0
```

进入左试除的上限是 p−1。左项为合数时，回到 (p−1,u+1,k)，总和不变。左素且 u≥2 时，进入 q 的完整试除。两条路径都允许任意外部串，见 [RefillMove](src/RefillMove.lean)。

## 1LQ 和 1LC 把左项补到 n+1

取 p,q 为至少 3 的奇数。在双素数试除后的 D0 配置上，O0 分别采用 1LQ 或 1LC。取 c 为 7 或 9。

1. 经 c 步启动 q+1 的试除，上限为 2。因 q+1 是偶数立即命中。随后回到旧分隔格，J1 和 Q0 让 P 从左块最后一格开始向右擦除。
2. 此时保留 p 个连续的 1，接着有 q+3 个 0、B 读 0 和右侧两个 1。这恰好是 **n+2 的试除入口，试除上限仅为 q+3**。不需要先擦写整个旧左块。从信号到此的时间为 `passCost 1 (q−2) + 3q + 12 + c`，与 p 无关。
3. n+2 是偶数，所选区间一定覆盖因子 2。纵使遗漏了更大的因子，仍能得到正标记。左合数回退送到 (n+1,3)，总和恰为 n+4。

[RefillCap.cap](src/RefillCap.lean) 证明了截短试除所需的充分条件。[RefillRise.rise、reload 和 reopen](src/RefillRise.lean) 分别证明精确耗时、从信号复位和从两素数入口开始的完整路径。`reopen` 允许任意左尾，右侧预留四个 0 后也可接任意串。固定增加 4 对应同一模 4 类。本包没有给这两张表提供空带启动证书。

## 1LL 从全零带启动

[RefillBoot.fromZero](src/RefillBoot.lean) 使用 A 和全零带，5571 步到达第 28 行的标准入口 (26,2)。这张表的复位使用两个连续的除数 2 计数器。由 [RefillWheel](src/RefillWheel.lean) 和 [RefillPulse](src/RefillPulse.lean) 可知，对于任意 p≥2、奇数 q≥1 的信号，先对 n+7 做上限为 q+8 的试除。

* 命中非平凡因子时，进入第 n+8 行。
* 未命中时，机器造出 (n+7,1) 形式的信号，再做一次相同的操作。这一步的信号未必来自两个素数。
* n+7、n+15、n+23 中有一个是 3 的倍数，而每次试除范围都覆盖 3。因此至多三轮，进入第 n+8、n+16 或 n+24 行。

右合数时的问题在于，机器也会补回左项，开始试除 n+1。这样便可能在找到分解之前换行。[RefillGrowth](src/RefillGrowth.lean) 证明任意偶数行 n≥6 都能到达某个更大的偶数行，增量属于 {2,8,10,16,18,24,26}。由此得到从全零带出发的无界行序列和所有时刻都有后继的结论。[RefillOrbit](src/RefillOrbit.lean) 还用远离读头的标记排除了整带配置重现。

## 一条实际路径

[RefillRoute](src/RefillRoute.lean) 逐段证明了以下标准行可达。每一步选择均由 Lean 验证。该链只列指定的里程点。

```text
28 → 36 → 52 → 76 → 92 → 100 → 116 → 124 → 148 → 166
```

在 148 行，机器走到 (139,9)。9 为合数，而 148=131+17，两个加数都为素数。由 `skipRight` 得到 (149,1) 形式的信号，再经 157 和 165 的试除到达 166 行。这条路径展示了必须区分右合数回退和双素数复位的原因。

独立 C++ 模拟在第 8,917,727 步抵达标准入口 (146,2)，第 14,319,674 步抵达 (139,9)，第 16,446,373 步抵达 (164,2)。在第一个和最后一个时刻之间，它逐步检查了总和为 148、右块连续且两项均至少为 3 的入口，另计初始右项 2，得到右项序列 2、3、4、5、6、7、8、9。以上三个时间和这段序列是有限模拟结果。Lean 验证了相关路径的存在和 5571 步的空带启动。

## 复验

使用 Lean 4.36.0、Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 及其依赖。将已编译的库目录以绝对路径置于 LEAN_PATH，确保 PATH 中有 lean 和 leanchecker。后两项复核分别使用 Python 3 和 C++17。

```sh
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B route.py | diff -u src/RefillRoute.lean -
tmp=$(mktemp -d)
c++ -std=c++17 -O2 audit.cpp -o "$tmp/audit"
"$tmp/audit" | diff -u logs/audit.log -
rm -rf "$tmp"
```

[check.sh](check.sh) 在临时目录按 [order.txt](order.txt) 单线程编译，随后逐模块调用 leanchecker 回放。[内核日志](logs/check.log) 与 [独立模拟日志](logs/audit.log) 分列。C++ 逐步核对 288 个局部复位样例及 1LL 空带路径，有限模拟不参与全称证明。上游归属与修改见 [NOTICE](NOTICE)。

