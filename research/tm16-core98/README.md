# 直接启动右试除与回退图的精确状态数

以 [dukedomlyx 与 OpenAI Codex 的 17 态验收表](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/18907f35d5d7f9b31c3ae4941987166c03a012dc)为出发点。**把试除入口 C 与 M 合并，仍有一类直接启动右试除的设计恰需 17 态。** 结论只约束下面的局部接口，不排除更换接口后解出[官网 16 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)。

## 状态预算

保留上游 Core 的 20 个转移等式和 C=M。六个编码位可任取。K 读 v 的反值时，写任意位并右移进 D。D 读 u 的反值时，写 w 右移进 X。X 读 u 时，写 w 的反值右移进 B。这是[Direct](src/Pivot16.lean)。当 K 写 z 且 z 是 x 的反值时，[pivot 和 double](src/PivotPath16.lean) 证明这三条指令能对任意大小的右操作数启动试除，双素数时再次到达 X。

为复用左侧数据，只要求存在一次从 X 出发、左邻为 w、当前和右侧全零的运行，未来某步读头越过左邻，到达相对坐标小于 −1 的地方。更左的有限串可任选，耗时不限。此条件没有要求成功升行。

* [unary、different、xOut、dOut](src/Pivot16.lean) 证明 u 必为 1，D、X 相异且都在核心之外。u=0 会导致空带右移。若 X 复用 B，会在 B 与 M 之间往返。若 X 复用兼容的 N，又会在空白上不断右移。
* 若 D1 有定义并保留任一停机格，至少需要 13 态。16 态中，10 个核心态加上 D、X，只剩 4 个可供其他控制使用，其中至少一个有停机格。
* 若再保留下表后继、E0 与 J0 指令不同，且 O 至少有一个停机格，[seventeen](src/ReturnGraph16.lean) 推出至少 17 态。下表所有格的写位和移动方向均可变化。没有预设任何状态名彼此不同。Lean 代码里的 y 表示 Q。

| 状态 | 读 0 后继 | 读 1 后继 |
|---|---|---|
| P | Q | P |
| Q | E | O |
| E | J | P |
| J | J | P |

[SharpGraph16.lean](src/SharpGraph16.lean) 给出满足这些局部条件的 17 态实例。它也核对了下面的 16 态例子只放弃 E0 和 J0 的区别。这里的达界仅指局部接口。

## 一台有明确缺口的 16 态子机

[Short.program](src/PivotPath16.lean) 采用 A B D E F G H I K L M N O P Q X 的编号，合并 E 和 J。唯一缺省格是 O0。从预设的数对入口出发，有以下全称结论。

* 左项 p≥4 是合数时，对任意 q≥2 都到达 (p−1,q+1)。
* p、q 都为素数时，完成两次试除并到达 X。此后的左转没有完成升行。
* p 为素数、q≥4 且 q、q−1 都为合数时，先后退两次，错误地进入 (q−2,3) 的试除。原来长 p−1 的块保留在左外侧，活跃两项之和变为 q+1。例如 (89,9) 跳到试除 (7,3)，[独立复算](logs/audit.log) 用了 407,289 步。此处描述的是预置数对，未从全零带到达它们。
* [Drift16.lean](src/Drift16.lean) 证明，全零带 0 态启动两步后进入 N 向右无限写 1。预置双素数且右外侧空白时，到达 X 后五步进入 E 向右无限读零。该机没有解决空带搜索。

## 重放

在 Lean 4.36.0 和相应 Mathlib 的 LEAN_PATH 环境下执行以下命令。

~~~bash
sha256sum -c SHA256SUMS
bash check.sh
python3 -B audit.py
~~~

[编译及重放日志](logs/check.log) 包含逐模块内核核验和主要定理的公理清单。Python 脚本从源码读取 16 态表并在绝对坐标上进行有限交叉检查。[来源和许可](NOTICE)。
