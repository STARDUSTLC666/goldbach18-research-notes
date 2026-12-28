# 任意有限输入上的 Relay17 停机判定

对固定的 [Relay17 表](label.txt)，无论选择哪个初态、读头位置以及有限的 1 分布，都可以判定是否会停机。交换 A 和 B 后的[状态 0 版](label0.txt)也满足同一个界。

**设包含初始读头及所有 1 的整数区间为 [L,R]，令 N=R−L。若在 t 次普通转移后停机，则**

```text
t < 17 · (N+2) · 2^(N+1) ≤ 17 · 2^(2N+3).
```

停机指当前状态 Q 正在读 1，该指令未定义。时间从初始配置的第 0 步起算。N 是区间直径，存储格数是 N+1。若给出对称区间 [−r,r]，可取 N=2r。

结论限于这张表及其重编号。R78 里用于归约所有偶数的无限输入有无穷多个 1，超出定理范围。此定理没有给出其他 17 态表的通用停机算法，也没有解决[空带搜索题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)。

## 为什么只须有限个配置

以读头为原点，把初始绝对区间的右端点当前的相对坐标记为 r。区间内有 N+1 位数据。移动不越界时，r 在 0 到 N 之间。越界时按以下规则处理。

* 越过左端时，读头只能进入 C、G、H、I、J、M、P。C、G、J、M、P 会一直向左走。H 与 I 进入一个由 H、I、L、F、M、G、B 组成的安全集合。此后仍可能回到原区间，但永远不会触发停机。
* 越过右端时，除了 F，所有可能抵达的状态都进入已证明不会停机的集合。若到达 F，它面对空白，F0 写回 0 并以 M 回到区间内。此时需额外记录一次 r=−1 的配置。

于是任何能停机的运行，从开始到停机时刻的每个配置都能编码为一个状态、一个取值在 −1 到 N 之间的端点和 N+1 位数据。如果两个时刻的编码相同，后续行为完全相同，剩余停机步数也必须相同。因此停机之前和停机时的 t+1 个配置互不相同，得到上面的界。

### 左端安全集合

[BoundaryLeft](src/BoundaryLeft.lean) 的 `Safe` 使用下列三个谓词。令 x(i) 为当前头位向右偏移 i 的位。

- Z(k) 表示坐标不大于 k 的位置全部为 0。
- T(k) 表示坐标不大于 k 的部分一旦出现 1，到 k 为止都是 1。
- U(k) 表示坐标不大于 k 的部分至多有一段连续的 1。

| 状态 | 条件 |
|---|---|
| H | T(0) |
| I | Z(0) |
| L | T(−1) |
| F | U(−1) |
| M | U(0)，且 x(0) 与 x(1) 至少有一位是 0 |
| G | U(0) |
| B | U(−1)，且 x(0) 与 x(−1) 至少有一位是 0 |

`safeStep` 逐项证明每个成员都有下一步，且下一步仍属于这个集合。由归纳得到任意时刻的活性 `safeLive`。

## Lean 定理

命名空间为 `TM17.Relay.Boundary`。所用的两个转移表和纸带语义均保留 R78 的实现。

| 文件 | 主要定理 |
|---|---|
| [BoundaryEscape](src/BoundaryEscape.lean) | `westLive`、`eastLive` 证明两侧的活性，`leftClass`、`rightClass` 穷尽合法转移的目标状态 |
| [BoundaryBox](src/BoundaryBox.lean) | `bounce` 处理 F 的回程，`confined` 证明每个能抵达的配置可以用上述位数编码，或永远有下一步 |
| [BoundaryCount](src/BoundaryCount.lean) | `haltBound` 给出较强计数界，`finiteBound` 给出指数界，`boundedIff` 把停机等价为在界处运行结果为空，`decidableTape` 给出判定程序 |
| [BoundaryZero](src/BoundaryZero.lean) | `endpoints` 接受任意端点，`byRadius` 处理对称区间，`haltBound0` 和 `decidableTape0` 处理状态 0 版 |

## 直接使用判定程序

[finite.py](finite.py) 跟踪绝对坐标，发现重复配置或进入安全集合就提前返回。有限二进制字两端补 0。头位从字的最左格开始以 0 编号，状态按 A=0 到 Q=16 编号。`--normalized` 改用 A 与 B 交换后的编号。长输入的时间及内存消耗可能很大。

```bash
python3 -B finite.py 1 --state 16
python3 -B finite.py 0 --state 0 --normalized
python3 -B finite.py 1010100000000100011 --state 1 --head 13
```

输出中的 `steps to certificate` 对于停机路径是精确停机时刻，对于不停机路径是程序识别到重复或越界安全条件的时刻。Python 代码独立于 Lean 证明，便于快速复算。

## 从头复核

使用 Lean 4.36.0 和 Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。将已构建的 Mathlib 及依赖路径加入 `LEAN_PATH` 后执行以下命令。

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash check.sh
python3 -B finite.py --audit | diff -u logs/audit.log -
```

[核验日志](logs/check.log) 包含逐模块内核重放与公理依赖。[有限复算记录](logs/audit.log) 覆盖一至九格的全部位串、内部头位与 17 个初态，越界后再独立跟踪 32 步。该检查不构成全称证明。来源、改动与授权见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
