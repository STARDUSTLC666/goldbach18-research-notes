# R86 · 记住上一条指令能否让 Next17 真停机

固定 [R85 的 Next17 表](table.txt)，O 态从 −27 单标记启动。允许新机器先自行运行任意步数。开始对应原机轨迹后，只要求在正常搜索期间逐步保持以读头为原点的整条纸带。新机器的控制态可以由原机刚刚执行的指令决定。原机有 34 条指令，因而同一个到达状态可根据来路拆开。状态映射允许多对一。

**这种方式至少需要 17 态。在 17 态内，统一状态名之后恰有四张表。所有指令都有定义，四张表从全零带的任意状态启动也都无法接上这段轨迹。** 这个结论不限制改造纸带中间形态、改变每段所用步数或存储更长历史的方案。

| 指令 | R85 | 可替换为 |
|---|---|---|
| Q0 | 0LP | 0LD |
| M0 | 0RB | 0RN |

这两处选择相互独立。E1 必须保留 0LM。正常运行时，Q0 左移后读取 J1 刚写的 1，D1 和 P1 同效。M0 若向右读到 0 就已经在穷尽循环内，其他情况下读取 1，N1 和 B1 同效。两种改动在穷尽后的作用不受本结论约束。

## 定理的精确范围

见 [HistoryMap](src/HistoryMap.lean) 的 `Redirects M f a offset`。用 x 和 y 表示原机时刻 t 和 t+1 的相邻配置。两者都在穷尽循环之外时，要求

`run M a (offset + (t+1)) = some (f (key x), y.2)`。

其中 `key x` 是原机状态和所读符号，`y.2` 是下一步的完整相对纸带。目标机起点 a 和自然数 offset 均任意，对应关系从原机第一步完成时算起。不预设原机是否会走进穷尽循环。

* [HistoryRead](src/HistoryRead.lean) 证明 59 组“前一指令、新读入位”确实出现在同一条正常轨迹上。证明复用了第 26 行和第 98 行的三个可达窗口。每次读到的新位置都附带一对相距两格、都偏离读头且读数不同的格子，足以区分左移和右移。无需假定剩余九组永远不可达。
* [HistoryMap](src/HistoryMap.lean) 的 `fits` 由这些观测强制确定动作。选出 17 条两种后续读数都出现过的前驱指令。两次递推就能把这 17 个前驱分开。`minimum` 给出状态下界，`noHalt` 证明当状态数不超过 17 时，任意配置都有下一步。
* [HistoryFour](src/HistoryFour.lean) 的 `classify` 和 `choices` 确定四张表。三次递推之后，除表中的两项外，D1 也似乎可以转到 D。但 D1 的后继读 1 时，原机执行 P1 并留在 P。目标机若改为 D1 自环，就会要求 P 和 D 共用控制态，与分离结论矛盾。
* [HistoryReal](src/HistoryReal.lean) 的 `attained` 证明四张表都能从原来的单标记起点满足要求，覆盖任意时长。
* [HistoryBlank](src/HistoryBlank.lean) 的 `noBoot` 证明任意全零起点和任意启动时间都不行。原机第一步后，相对位置 −26 和 +1 同时为 1。四种表从全零带出发，前四步可直接检查，之后要么一直向空白侧移动，要么在两个空格间来回。这两个位置永远不能同时为 1。证明经重命名推广到任意满足上述要求的至多 17 态表。

这没有解出[官网空带停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)。如果另行构造机器，可以保留试除的数学语义，允许回退和升行走不同的纸带轨迹。

## 复核

在与 [lean-toolchain](lean-toolchain) 一致的 Lean 4.36.0 和 Mathlib 环境中，确保 `lean`、`leanchecker` 和 Mathlib 的导入路径可用。在本目录执行

```bash
sha256sum -c SHA256SUMS
bash check.sh
python3 audit.py
```

[检查顺序](order.txt) 包括 20 个 R85 依赖模块和 5 个新增模块。[编译与内核记录](logs/check.log) 对每个模块均单独调用 leanchecker。[独立脚本](audit.py) 直接读取转移表，从绝对坐标模拟至发现 59 组观测，再独立枚举改表，结果见[运行记录](logs/audit.log)。模拟只复核有限样例。全称结论来自 Lean 证明。

源代码谱系与上游贡献见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
