# 17 态零段编码，J0 的一个方向位决定能修复哪种回撤

[Lean 源码](src/SparseRight.lean) 在 `TM17.Sparse.Retreat` 中给出两张表。固定其余指令，只改 J 读 0 时的移动方向。向左时，任意左素右合输入都能精确下降到下一个数对。向右时，任意左合数输入都能精确下降。**两个结论分别属于两张不同的表。** 对于这两张表的全部补全和任意初态，空带都会漂移，尚未得到[官方题目](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)要求的搜索机。

## 表与表示

A 至 Q 为状态 0 至 16。每行先列读 0，再列读 1。符号 `---` 表示停机，`???` 表示可独立填任意合法指令或停机。J0 中的 d 分别取 L 与 R。

```text
A 0RA 0RK   B 0RB 1LE   C 1LP ???   D 0LJ 1RO
E 1LG ---   F 0RF 0LM   G 0LG 1LH   H 0LI 0LH
I 0RL 1RA   J 0dJ 0LC   K 1RN 0RD   L 1RL 1RF
M 1LG 1RB   N 0RN 0RB   O 0RQ ???   P 0LP 1RO
Q 1RB ???
```

[零段试除](src/Sparse.lean) 使用 `101 [p−1] B1 [q+1] 11` 表示 (p,q)，方括号内为 0 的个数，B 紧接着读一个 1。首尾允许任意有限外部串，未列出的位置为 0。令 T(n) 为试除时间，a(n) 为 n 的最大真因数减 1。

* `rightComposite` 证明 J0=0LJ 时，若 p 素、q≥2 合，(p,q) 经过 T(p)+q+2+T(q)+q−a(q)+4+2p+1 步变成 (p−1,q+1)。试除 q 失败，J 从右块向左扫到中间的 1，J1 与 C0 将该标记左移一格，P 再向左重建 101。
* `leftComposite` 证明 J0=0RJ 时，若 p≥2 合，(p,q) 经过 T(p)+a(p)+2p+5 步变成 (p−1,q+1)。试除 p 失败，J 从左块向右扫到中间的 1，后续操作相同。
* `stop` 与 `stopNow` 证明 J0=0RJ 时，若 p 素、q≥4、q 与 q−1 合、q−2 素，则在右块依次试除 q、q−1、q−2，最后 E 读到 1 而停机。

## 对 (89,9) 的完整结论

在下表所列的两段路径中，机器均不读取 C1、O1、Q1。`exact98` 适用于任意外部串。J0 向左的情形若左侧外部串为空，接下来的漂移由 `fork98` 证明。

| J0 | 从 (89,9) 出发的步数 | 结果 |
|---|---:|---|
| 0LJ | 407,261 | (88,10)，再试除 88 后丢失左端，P 向左漂移 |
| 0RJ | 407,587 | E 读到 1，停机 |

这些步数从指定数对起算。空带情形由 `startDrift` 单独处理。借助 [Drifts.forever](src/SparseTrap.lean) 可从漂移推出每一时刻都有运行配置。漂移性质本身无法判定官方的停机等价。

## 复核

Lean 4.36.0，Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。将已构建的 Mathlib 和依赖的绝对路径加入 `LEAN_PATH` 后，在本目录执行以下命令。[内核重放记录](logs/check.log) 含公理依赖。独立的 Python 模拟不作为 Lean 的前提。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -B demo.py | diff -u logs/demo.log -
```

改编自 skayla2007 与 OpenAI Codex 的 Apache-2.0 试除构造，来源和改动见 [NOTICE](NOTICE) 与 [LICENSE](LICENSE)。
