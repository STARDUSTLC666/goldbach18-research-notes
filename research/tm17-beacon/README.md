# Beacon17 用同一张表在两张周期纸带上搜索，穷尽时停机

**已证明的命题**　给定下文两张纸带，每次都以状态 0 启动同一张 17 态二符号表。至少一次运行停机，当且仅当存在没有两素数分解的偶数 n≥4。哪一次在第 t 步停机，就可以在该次负责的数列中找到反例 n≤t。

**与[官网题目](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)的差距**　官网只允许一次全零带启动。本表需要两次非空输入，且每张带的右侧都预先含有无穷多个 1。换回全零带后，所有 17 个起点均不停机。本文没有证明强哥德巴赫猜想，也没有给出官网空带题的解答。

## 两次运行

令 s 分别为 6 和 8。头从坐标 0 开始。纸带上为 1 的位置恰好是

```text
−s, 1−s, 3−s, 0, 5, 6, 9, 10, 13, 14, …
```

右端从第 7 格起重复 `0011`。两次运行仅在左边三个标记的位置上有区别。第一张检查 6、10、14、…，第二张检查 8、12、16、…。4 由 2+2 单独处理。给定起点 s 和步数 t，[timedFirst0](src/BeaconZero.lean) 证明停机时存在首个失败下标 k，之前各行都有分解，且

```text
s(k+1) + 2k² ≤ t
s + 4k ≤ t
```

[BeaconTarget](src/BeaconTarget.lean) 保存官网原命题 `PublicGoal`，并把双输入命题写为 `WithTwoTapes`。`suppliedTarget` 见证两次共用同一张状态 0 表，`publicShape` 证明同时改用空带才得到官网命题。`sameTableBlank` 精确刻画了直接把本表换成空带所需的额外数学结论。

## 转移表

这是 [machine0](src/BeaconZero.lean) 的编号，A 至 Q 对应 0 至 16。每行先读 0 再读 1。三字符依次表示写入位、移动方向和新状态。唯一未定义的指令是 C 读 1。

```text
0RA1LM_0RK0RB_1LJ---_0RE1RQ_0RE1RO_0LM0RF_1LG0LH_1LI1LH_0RL1RB_0LJ1RI_0RD1RN_1RF1RL_0LG1RA_0RA0RN_0LP1LO_0LP0LC_0RL0LA
```

下面用[原始编号](label.txt)说明程序，入口是 B。互换 A、B 和所有对应跳转目标即可得到上表。Lean 证明了每一步的对应关系。

## 一行如何结束

在总和 n≥6 的行内从 (p,q)=(n−3,3) 出发。初始搜索省去右项 2 不会遗漏分解，若有一项为 2，可把它放在左边。以 B 读头为原点，标记位于 −p−3、−p−2、−p、0、q+2、q+3，右边可接任意有限串。[试除核](src/BeaconCore.lean) 先检查 p，若通过再检查 q。

* **遇到合数**　[BeaconStep](src/BeaconStep.lean) 的 `seek` 让 E 向右找到标记。O 检查下一格，单个 1 表示已找到中间标记，连续两个 1 表示应先跳过右端再向左寻找。P 找中间标记，J 找左端。只要 p≥3，两条路径都精确到达 (p−1,q+1)。
* **候选穷尽**　当 p=2 且 q 是合数，标记左移后恰落入 F 的清除范围。`noMiddle` 证明 P 再次向左时直接遇到左端的两个 1，C 因而在 1 上停机。`edge` 给出从最后一对到停机的精确时间。这个局部条件只涉及剩余候选。整行结论由 [failure](src/BeaconLine.lean) 证明。
* **找到素数对**　Q 读 1 后重用两段间隔，对 n+2 从除数 q+1 开始试除。n+2 为偶数，所以一定识别出一个非平凡因数。`transfer` 将接着的 `0011` 用于建立 (n+1,3) 的完整试除入口，总和增加 4。`row`、`rows` 对整行及任意多次成功复位作归纳。[BeaconInfinite](src/BeaconInfinite.lean) 用有限前缀与无限带的逐步一致性转到无限运行。

## 有限输入和更短的换行

| 初始右端两个 1 后附加的内容 | 适用条件 | Lean 结论 |
|---|---|---|
| k 组 `0011`，其后全零 | 偶数 n≥6 | [finiteIff](src/BeaconFinite.lean) 证明停机当且仅当 n、n+4、…、n+4k 至少一行失败。全部成功后进入空白区向右持续移动。 |
| 2k 个 1，其后全零 | 偶数 n≥6，且每个 j<k 都有 n+2j+1 为合数 | [finiteTwoIff](src/BeaconTwo.lean) 证明停机当且仅当 n、n+2、…、n+2k 中存在失败行。 |

`longTwoIff` 用阶乘构造满足第二行条件的任意长区间，起点可任意大。它没有给出所有起点的步长 2 复位。`sixteenTwo` 用具体素数证书证明从 1328 出发，接 32 个 1 后可连续推进到 1360 的入口。这个例子没有检验第 1360 行的结果。

## 空带与任意有限带

[BeaconBlank](src/BeaconBlank.lean) 在原始编号下证明，空带从 A、B、D、E、J、K、N、O、P 起跑，至迟第 3 步起头中心配置固定。其余 8 个起点的完整配置两两不同。17 个起点都永不停机。[BeaconCount](src/BeaconCount.lean) 对所有有限带证明了一个可判定性结果。若初始头位与所有 1 落在直径为 N 的一个区间内，停机时刻必满足 t < 17·(N+2)·2^(N+1)。这个结论限于本表。

## 复核

使用 Lean 4.36.0 和 Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。将编译好的 Mathlib 与依赖加入 LEAN_PATH，令 PATH 包含 lean 和 leanchecker。用 Python 3.10 或更新版本运行有限样例。

```sh
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
python3 -B two_audit.py | diff -u logs/two_audit.log -
python3 -B beacon_finite.py --audit | diff -u logs/beacon_finite.log -
```

[内核重放记录](logs/check.log)覆盖 19 个模块。三个 Python 程序分别检查表和有限轨迹、步长 2 的例子、有限带判定器。它们均不参与 Lean 证明。例如[模拟记录](logs/audit.log)中的 (2,4) 是从最后一个候选开始的局部测试，不能据此判断总和 6 没有分解。许可和归属见 [NOTICE](NOTICE)。
