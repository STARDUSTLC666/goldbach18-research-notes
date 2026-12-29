# 合并 C 和 M 后，右试除入口与换行的冲突

从 [dukedomlyx 的 17 态验收表](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/18907f35d5d7f9b31c3ae4941987166c03a012dc/lean/Conjectures/Goldbach/TmGoldbach17BlankSearch.lean) 出发。C1 和 M1 在原表中都是 1LG。将 B0 改为 0LM，删去 C，保留 O0 停机，允许任意改写 D0 和两种计数符号 r、v。D0 有 64 种正常动作及停机，共 **260 张 16 态表**。Lean 证明其中没有一张能同时保留下述两个接口。该结论只涉及这个压缩族和这两处接口。

## 两个要求

1. 从原表检查完左素数 5、右数是 3 时的 D0 出口出发。读头坐标为 0，纸带为 1 的坐标恰是 −6、−5、−4、−3、1、2。要求第一次出现 B 读 0 时，左边由近到远六格为 110001，右邻是 0。这仅检查原表启动右试除时应有的局部图案。
2. 双素数成功出口中，状态 D，左邻两格为 0，右边含当前格全为 0。更左边允许任意有限串。要求以后能出现一次 B 读 0 且左邻为 1。任何原标准行首都符合这个条件。

两个要求均不设时间上限。见 [Merge16.lean](src/Merge16.lean) 的 `opens_iff`、`no_rise`。`visit` 表示某个条件的首次命中。`second` 中右侧空列表表示无限个 0。

## 为什么冲突

通过第一个要求的恰好有 **13 张**。每格列出允许的 D0。

| v | r | D0 |
|---|---|---|
| 0 | 0 | 0RB、0RO、0RF、0RN |
| 0 | 1 | 0RB、0RO、0RF、0RN、0LA |
| 1 | 0 | 0RB、0RO |
| 1 | 1 | 0RB、0RO |

从双素出口出发，0RB 导致在 B0 与 M0 间循环，0RO 下一步就遇到 O0。0RF、0RN、0LA 都会进入在空白上不断向右写 1 的轨道。因此，即使任意延迟也不会满足第二个要求。

`tested` 对每个选择核验 60 步内的证书。`rejects`、`trapped`、`noWave` 把证书提升到任意步数。仅仅在前 60 步没有进入目标不能排除任何表，必须发现错误的首次入口、提前停机、无限右移或可复现的循环。证明不依赖 Mathlib。

在 Lean 4.36.0 下执行 `bash check.sh`，然后用 `python3 -B audit.py` 复算有限样例。见[内核重放](logs/check.log)和[交叉复核](logs/audit.log)。
