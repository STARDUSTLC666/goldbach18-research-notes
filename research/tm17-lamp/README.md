# Lamp16 · 全零带启动的最短时间与唯一表

**在以下仅有三个自由项的 16 态表族中，若要求从全零带进入任一左数 p≥3、右数为 3 的标准试除起点，最少需要 116 步。** 达到这个下界的表与起态分别唯一。这张表到达 (3,3) 后进入了另一条无限增长轨道，未能继续枚举偶数行。下界不适用于其他 16 态设计。

## 表族

[表文件](table.txt)中 A 至 P 表示状态 0 至 15。下划线分隔各行。行内先读 0，再读 1。`---` 表示未定义，即停机。

```text
1LP0LJ_0LE0RB_1RC1RK_0RO1LA_1LG---_0RF1LM_0LG1LH_0LH0LI_0RC1RL_0RI0LP_1RN1RD_0RL1RF_1LG1RB_0RN0RB_1LO1LJ_1LI1LP
```

[LampTable.family](src/LampTable.lean) 允许 A0、D1、A1 分别取 64 条正常动作之一或停机。其余 29 项固定。每个表允许任选 16 个起态。该族来自 R87 的 Phase17，删掉原 P，原 C、A 互换，原 Q 重命名为 P。内部证明临时使用旧标签复用试除定理。`sameStep` 与 `sameRun` 逐步将旧标签的轨迹对应到这 16 个状态。

目标的局部带形从左至右为 `00 11 0^(p−1) [B 0] 1111 0`，读头处于方括号内的 0。更远处允许任意有限串，外部全零。运行采用双向无限纸带和以读头为原点的相对坐标。

* [unique16](src/LampTable.lean) 证明所有 65³ = 274,625 张表、共 4,394,000 种表与起态组合中，若在 t≤116 时满足目标，则必须从 A 启动，三项分别为 1LP、1LA、0LJ，且 t=116。`exactStart` 给出达到下界的实例。
* [LampBase](src/LampBase.lean) 只观测必要的局部窗口。若一段前缀从未查询某些表项，则这一段对这些表项的任意填法都相同。[LampWindow](src/LampWindow.lean) 先定 A0，再定 D1 的目标态，最后分类核实其余选择。内核计算通过 `decide +kernel` 执行。对其余初态的排除来自 [PhaseBlank](src/PhaseBlank.lean)。
* [audit.py](audit.py) 另用绝对坐标和非零格集合模拟。第一次读自由项时才分支，其他未读项按 65 的幂赋权。该脚本还核对前 32 个增长时刻。全称证明不依赖脚本输出。

## 启动以后的实际运行

| 完成步数 | 状态 | 机器所处位置 |
|---:|:---:|---|
| 116 | B | 标准候选 (3,3) |
| 248 | D | 合并后 n=6、标记长度为 1 的出口 |
| 597 | D | 右侧固定为 2 的增长轨道，初始左数为 3，左边额外保留六个 1 |

[LampOrbit](src/LampOrbit.lean) 给出三个时刻，随后 [PhaseShift.grow](src/PhaseShift.lean) 证明每隔 p²+11p+36 步左数从 p 变为 p+2。`defined` 和 `distinct16` 对每个时刻证明空带运行永不停机且完整构型从不重复。表中唯一的未定义动作 E1 在这条轨道上始终没有执行。

## 与官网目标的关系

[LampGoal](src/LampGoal.lean) 对照[16 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)与 [17 态题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)。`haltExact` 和 `padGoal` 证明，对任意完整的 16 态解，加入不可达的第 17 行后，每一个停机时间都保持不变，因而连同 n≤2t+4 一起满足 17 态目标。这里未给出逆向归约。

对上述特定表，`remaining` 证明它满足停机规约当且仅当所有 n 都不是偶数哥德巴赫反例。要用它交卷仍须证明强哥德巴赫猜想。两题均未由本包解决。

## 重放

使用 Lean 4.36.0 与匹配的 Mathlib，将其依赖目录的绝对路径加入 `LEAN_PATH` 后运行

```sh
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

按 [order.txt](order.txt) 编译 20 个模块并分别调用 `leanchecker`。见[内核记录](logs/check.log)、[独立复核](logs/audit.log)与[来源](NOTICE)。

